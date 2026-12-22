import Q473Plus.Effect.ChildTags

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {Input : Type}

structure Stage (a : Ranked K) (n : ℕ) where
  V : ∀ i, Set ↥(a.family.powers.W i)
  D : ℕ → ℕ

structure Stage.Valid {a : Ranked K} {n : ℕ} (s : Stage a n) : Prop where
  irrBase : IrreducibleSpace a.family.B
  hr : a.r = a.r.pred + 1
  hd : a.d = a.d.pred + 1
  dim : topologicalKrullDim a.family.B ≤ a.d.pred
  bound : ∀ i < n, topologicalKrullDim (a.family.powers.W i) < s.D i
  irr : ∀ i < n, ∀ b, IrreducibleSpace ↥(a.family.powers.p i ⁻¹' {b})
  fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(a.family.powers.p i ⁻¹' {b}) ≤ a.r.pred
  op : ∀ i ≤ n, IsOpen (s.V i) ∧ (s.V i).Nonempty
  proj : ∀ i < n, s.V i = a.family.powers.p i '' s.V (i+1)

theorem projected_valid (a : Ranked K) [Smooth a.family.π] [IrreducibleSpace a.family.B]
    (n r d : ℕ) (hr : a.r = r+1) (hd : a.d = d+1)
    (dim : topologicalKrullDim a.family.B ≤ d)
    (D : ℕ → ℕ) (bound : ∀ i < n, topologicalKrullDim (a.family.powers.W i) < D i)
    (irr : ∀ i < n, ∀ b, IrreducibleSpace ↥(a.family.powers.p i ⁻¹' {b}))
    (fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(a.family.powers.p i ⁻¹' {b}) ≤ r)
    (image : ℕ → Input → Input)
    (denote : ∀ i, Input → Set ↥(a.family.powers.W i))
    (spec : ∀ i c, denote i (image i c) = a.family.powers.p i '' denote (i+1) c)
    (u : Input) (op : IsOpen (denote n u)) (ne : (denote n u).Nonempty) :
    Stage.Valid (a := a) (n := n) ⟨fun i => denote i (projectedCodes image n u i),D⟩ := by
  obtain ⟨_,ho,proj⟩ := projectedCodes_geometry a image denote spec n u op ne
  refine ⟨inferInstance, by simp [hr], by simp [hd], ?_, bound, irr, ?_, ho, proj⟩
  · rw [hd, Nat.pred_succ]; exact dim
  · rw [hr, Nat.pred_succ]; exact fib

noncomputable def Stage.branch {a : Ranked K} {n : ℕ} (s : Stage a n) (h : s.Valid) :
    Option (Fin n) → Smaller rank a
  | none => by
    letI := h.irrBase
    exact a.baseChild s.V a.d.pred h.hd h.dim (h.op 0 (Nat.zero_le n)).1 (h.op 0 (Nat.zero_le n)).2
  | some i => a.fibreChild s.V a.r.pred h.hr i.val (s.D i.val)
      (lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) (h.bound _ i.isLt))
      (h.op _ i.isLt).1 (h.proj _ i.isLt)
      (fun b _ => h.irr _ i.isLt b) (fun b _ => h.fib _ i.isLt b)

variable (stage : ∀ a : Ranked K, ∀ n : ℕ, Input → Stage a n)
  (valid : Ranked K → ℕ → Input → Bool)
  (sound : ∀ a n u, valid a n u = true → (stage a n u).Valid)

noncomputable def geometricChild (a : Ranked K) (n : ℕ) (u : Input) (j : Option (Fin n)) :
    Ranked K :=
  if h : valid a n u = true then ((stage a n u).branch (sound a n u h) j).val else a

theorem geometricChild_spec (a : Ranked K) (n : ℕ) (u : Input) (h : valid a n u = true) :
    (∀ j, Prod.Lex (· < ·) (· < ·) (geometricChild stage valid sound a n u j).rank a.rank) ∧
    (geometricChild stage valid sound a n u none).family =
      a.family.powers.basePart (stage a n u).V ∧
    ∀ i : Fin n, (geometricChild stage valid sound a n u (some i)).family =
      a.family.powers.fibrePart (stage a n u).V i.val := by
  simp only [geometricChild,h,↓reduceDIte]
  exact ⟨fun j => ((stage a n u).branch (sound a n u h) j).property,rfl,fun _ => rfl⟩

theorem geometric_witness (root : Ranked K)
    (checks : ∀ a : Subtype (generated root (geometricChild stage valid sound)),
      Option (ProjectionPacket (generated root (geometricChild stage valid sound)) Input) → ∀ n,
      ProjectionChecks (generated root (geometricChild stage valid sound)) a n)
    (a : Subtype (generated root (geometricChild stage valid sound))) (n : ℕ) (u : Input)
    (h : valid a.val n u = true)
    (view : (checks a (some (packet root (geometricChild stage valid sound) a n u)) n).V =
       (stage a.val n u).V)
    (avoid : (checks a (some (packet root (geometricChild stage valid sound) a n u)) n).avoids = true) :
    let P := generated root (geometricChild stage valid sound)
    ∃ (i : ProjectionPacket P Input) (m : ℕ)
      (x : Smaller (measure P) a) (y : Fin m → Smaller (measure P) a),
        readPacket P a i = .projection m x.val (fun k => (y k).val) ∧
        x.val.val.family = a.val.family.powers.basePart (checks a (some i) m).V ∧
        (∀ k, (y k).val.val.family =
          a.val.family.powers.fibrePart (checks a (some i) m).V k.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W m,
          z ≫ a.val.family.powers.q m ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ (checks a (some i) m).V m := by
  obtain ⟨drop,base,fib⟩ := geometricChild_spec stage valid sound a.val n u h
  refine witness root (geometricChild stage valid sound) checks a n u drop ?_ ?_ avoid
  · rw [view]; exact base
  · rw [view]; exact fib

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
