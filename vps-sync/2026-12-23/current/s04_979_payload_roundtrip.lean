import s04_979_sparse_roundtrip

namespace Q473Plus.Effect.Search979.Witness
noncomputable section
set_option maxHeartbeats 1200000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {d m s r c : ℕ}

abbrev RawPoly (L : Type) [Field L] (m : ℕ) := MvPolynomial (Fin m) L
abbrev RawPair (L : Type) [Field L] (m : ℕ) := RawPoly L m × RawPoly L m
abbrev RawChart (L : Type) [Field L] (m : ℕ) :=
  RawPoly L m × List (List (Fin m) × RawPair L m)
abbrev RawOverlap (L : Type) [Field L] (m c : ℕ) :=
  Fin c × Fin c × RawPoly L m × List (RawPair L m × RawPair L m)

abbrev RawPayload (K L : Type) [Field L] (d s r c : ℕ) :=
  (Fin d → K) × List (RawPoly L (r+1)) × (Fin (r+1) → RawPair L s) ×
    (Fin c → RawChart L (r+1)) × List (RawOverlap L (r+1) c)

abbrev PackedPayload (K : Type) (d s r c : ℕ) :=
  (Fin d → K) × List (Sparse K d (r+1)) × (Fin (r+1) → FractionData K d s) ×
    (Fin c → Chart K d (r+1)) × List (Overlap K d (r+1) c)

private theorem list_inverse {A B : Type} (f : A → B) (g : B → A)
    (h : ∀ x, g (f x) = x) (xs : List A) : (xs.map f).map g = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, h, ih]

variable (b : PowerBasis K L)

def packChart979 (x : RawChart L m) : Chart K b.dim m :=
  (packPolynomial b x.1, x.2.map fun t => (t.1, packFraction b t.2))

def unpackChart979 (x : Chart K b.dim m) : RawChart L m :=
  (interpretPolynomial b x.1, x.2.map fun t => (t.1, interpretFraction b t.2))

theorem chart_inverse979 (x : RawChart L m) :
    unpackChart979 b (packChart979 b x) = x := by
  apply Prod.ext
  · exact interpret_packPolynomial b x.1
  · unfold unpackChart979 packChart979
    dsimp only
    apply list_inverse
    intro t
    simp only [interpret_packFraction, Prod.mk.eta]

def packOverlap979 (x : RawOverlap L m c) : Overlap K b.dim m c :=
  (x.1, x.2.1, packPolynomial b x.2.2.1,
    x.2.2.2.map fun t => (packFraction b t.1, packFraction b t.2))

def unpackOverlap979 (x : Overlap K b.dim m c) : RawOverlap L m c :=
  (x.1, x.2.1, interpretPolynomial b x.2.2.1,
    x.2.2.2.map fun t => (interpretFraction b t.1, interpretFraction b t.2))

theorem overlap_inverse979 (x : RawOverlap L m c) :
    unpackOverlap979 b (packOverlap979 b x) = x := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext (interpret_packPolynomial b x.2.2.1) ?_))
  unfold unpackOverlap979 packOverlap979
  dsimp only
  apply list_inverse
  intro t
  simp only [interpret_packFraction, Prod.mk.eta]

def packPayload979 (x : RawPayload K L b.dim s r c) : PackedPayload K b.dim s r c :=
  (x.1, x.2.1.map (packPolynomial b), fun i => packFraction b (x.2.2.1 i),
    fun i => packChart979 b (x.2.2.2.1 i), x.2.2.2.2.map (packOverlap979 b))

def unpackPayload979 (x : PackedPayload K b.dim s r c) : RawPayload K L b.dim s r c :=
  (x.1, x.2.1.map (interpretPolynomial b), fun i => interpretFraction b (x.2.2.1 i),
    fun i => unpackChart979 b (x.2.2.2.1 i), x.2.2.2.2.map (unpackOverlap979 b))

theorem payload_inverse979 (x : RawPayload K L b.dim s r c) :
    unpackPayload979 b (packPayload979 b x) = x := by
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact list_inverse _ _ (interpret_packPolynomial b) x.2.1
  · exact funext fun i => interpret_packFraction b (x.2.2.1 i)
  · exact funext fun i => chart_inverse979 b (x.2.2.2.1 i)
  · exact list_inverse _ _ (overlap_inverse979 b) x.2.2.2.2

def packAt979 (e : d = b.dim) (x : RawPayload K L d s r c) : PackedPayload K d s r c :=
  e.symm ▸ packPayload979 b (s := s) (r := r) (c := c) (e ▸ x)

def unpackAt979 (e : d = b.dim) (x : PackedPayload K d s r c) : RawPayload K L d s r c :=
  e.symm ▸ unpackPayload979 b (s := s) (r := r) (c := c) (e ▸ x)

theorem payload_at_inverse979 (e : d = b.dim) (x : RawPayload K L d s r c) :
    unpackAt979 b e (packAt979 b e x) = x := by
  subst d
  exact payload_inverse979 b x

def packedCandidate979 (nPred aPred dPred : ℕ) (e : dPred + 1 = b.dim)
    (x : RawPayload K L (dPred+1) s r c) : Presentation K :=
  ⟨nPred,aPred,dPred,s,r,c,packAt979 b e x⟩

theorem payload_roundtrip979 [Encodable K] (nPred aPred dPred : ℕ) (e : dPred + 1 = b.dim)
    (x : RawPayload K L (dPred+1) s r c) :
    unpackAt979 b e (packAt979 b e x) = x ∧
    decode K (encode K (packedCandidate979 b nPred aPred dPred e x)) =
      some (packedCandidate979 b nPred aPred dPred e x) :=
  ⟨payload_at_inverse979 b e x, recover K _⟩

#print axioms payload_at_inverse979
#print axioms payload_roundtrip979
end
end Q473Plus.Effect.Search979.Witness
