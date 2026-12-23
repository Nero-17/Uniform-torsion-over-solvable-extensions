import s04_1010_2

namespace Q473.CE74.Ordered1010
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Q473Plus.Effect.Payload Q473Plus.Effect.Payload.GeometricFamily
noncomputable section
set_option maxHeartbeats 600000

variable {K : Type} [Field K] (F : GeometricFamily K)
  (b : Spec (CommRingCat.of K) ⟶ F.B)

def forgetTotal : F.points b ↪ Fibre F b where
  toFun x := ⟨x.val, x.property.1⟩
  inj' := by
    intro x y h
    have ht := congrArg (fun y : Fibre F b => y.val) h
    exact Subtype.ext ht

def fullStage (i : ℕ) (a : Fin i → F.points b) : Stage F b i :=
  (ordered F b i).symm (fun j => forgetTotal F b (a j))

theorem fullStage_append (i : ℕ) (a : Fin i → F.points b) (x : F.points b) :
    fullStage F b (i+1) (Fin.snoc a x) =
      extend F b i (fullStage F b i a) (forgetTotal F b x) := by
  unfold fullStage
  rw [← append]
  apply congrArg (ordered F b (i+1)).symm
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

variable (Z : ∀ i, Set ↥(F.powers.W i)) {k n : ℕ}

/-- Only the added coordinate is chosen from the embedding. The fixed
prefix ranges over all ordered tuples of admissible points. -/
theorem bad_extensions (hb : F.valid b) (s : Fin k ↪ F.points b)
    (i : ℕ) (a : Fin i → F.points b)
    (outside : (fullStage F b i a).val (IsLocalRing.closedPoint K) ∉ Z i)
    (bad : ∀ j : Fin k, (fullStage F b (i+1) (Fin.snoc a (s j))).val
      (IsLocalRing.closedPoint K) ∈ Z (i+1)) :
    (F.powers.fibrePart (fun j => (Z j)ᶜ) i).occurs k := by
  let z := fullStage F b i a
  let A := F.powers.fibrePart (fun j => (Z j)ᶜ) i
  have hvalid : A.valid z.val := by
    refine ⟨?_, outside⟩
    change z.val ≫ F.powers.q i ≫ F.t = _
    rw [← Category.assoc, z.property, hb.1]
  let w : Fin k → Stage F b (i+1) := fun j =>
    extend F b i z (forgetTotal F b (s j))
  have hz (j : Fin k) : (w j).val (IsLocalRing.closedPoint K) ∈ Z (i+1) := by
    have h := bad j
    rw [fullStage_append] at h
    exact h
  let v : Fin k → A.points z.val := fun j =>
    ⟨(w j).val, IsPullback.lift_fst .., fun h => h (hz j)⟩
  refine ⟨z.val, hvalid, ⟨⟨v, ?_⟩⟩⟩
  intro j l he
  have hv := congrArg (fun y : A.points z.val => y.val) he
  have hw : w j = w l := Subtype.ext hv
  have hh := congrArg (lastPoint F b i) hw
  unfold w at hh
  rw [last_extend, last_extend] at hh
  exact s.injective ((forgetTotal F b).injective hh)

/-- Descend the same exceptional loci through every power, including
the nullary power. No coordinate of a prefix has to be distinct. -/
theorem descend_full (hb : F.valid b) (s : Fin k ↪ F.points b)
    (exclude : ∀ i < n, ¬ (F.powers.fibrePart (fun j => (Z j)ᶜ) i).occurs k)
    (top : ∀ a : Fin n → F.points b, (fullStage F b n a).val
      (IsLocalRing.closedPoint K) ∈ Z n) :
    ∀ i ≤ n, ∀ a : Fin i → F.points b, (fullStage F b i a).val
      (IsLocalRing.closedPoint K) ∈ Z i := by
  have go : ∀ d i : ℕ, i + d = n → ∀ a : Fin i → F.points b,
      (fullStage F b i a).val (IsLocalRing.closedPoint K) ∈ Z i := by
    intro d
    induction d with
    | zero =>
      intro i hi
      rw [Nat.add_zero] at hi
      subst i
      exact top
    | succ d ih =>
      intro i hi a
      by_contra h
      apply exclude i (by omega)
      apply bad_extensions F b Z hb s i a h
      intro j
      exact ih (i+1) (by omega) (Fin.snoc a (s j))
  intro i hi
  exact go (n-i) i (by omega)

theorem descend_zero (hb : F.valid b) (s : Fin k ↪ F.points b)
    (exclude : ∀ i < n, ¬ (F.powers.fibrePart (fun j => (Z j)ᶜ) i).occurs k)
    (top : ∀ a : Fin n → F.points b, (fullStage F b n a).val
      (IsLocalRing.closedPoint K) ∈ Z n) :
    b (IsLocalRing.closedPoint K) ∈ Z 0 :=
  descend_full F b Z hb s exclude top 0 (Nat.zero_le n) Fin.elim0

theorem descend_sample (hb : F.valid b) (s : Fin k ↪ F.points b)
    (exclude : ∀ i < n, ¬ (F.powers.fibrePart (fun j => (Z j)ᶜ) i).occurs k)
    (top : ∀ a : Fin n → F.points b, (fullStage F b n a).val
      (IsLocalRing.closedPoint K) ∈ Z n) (i : ℕ) (hi : i ≤ n) (a : Fin i → Fin k) :
    (fullStage F b i (fun j => s (a j))).val (IsLocalRing.closedPoint K) ∈ Z i :=
  descend_full F b Z hb s exclude top i hi _

end
end Q473.CE74.Ordered1010
