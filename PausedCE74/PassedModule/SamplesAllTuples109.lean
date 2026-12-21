import SamplesFibreThreshold67

namespace Q473Plus.Effect.FiniteProof
open Machine Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry

theorem allTuples109 {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (cost : Option (Fin n) → ℕ)
    (cap : ∀ i k, (s.actualLabels h (some i)).family.occurs k → k ≤ cost i)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} (hb : a.family.valid b) :
    ∃ m : ℕ, ∃ e : Fin m ≃ a.family.points b,
      m ≤ max (cost none) (Finset.univ.sup (fun i : Fin n => cost (some i))) ∧
      (Finset.univ.sup (fun i : Fin n => cost (some i)) < m →
        (a.family.powers.basePart s.V).valid b ∧ m ≤ cost none ∧
        ∀ j ≤ n, ∀ u : Fin j → a.family.points b,
          (∀ i, e (e.symm (u i)) = u i) ∧
          ¬ a.family.powers.good s.V e.toEmbedding
            (List.ofFn (fun i => (e.symm (u i)).val)).reverse) := by
  classical
  let N := max (cost none) (Finset.univ.sup (fun i : Fin n => cost (some i)))
  have bound : ∀ m, (Fin m ↪ a.family.points b) → m ≤ N :=
    fun _ points => fibreThresholdMax67 s h avoid cost cap points hb
  haveI : Finite (a.family.points b) := by
    by_contra hf
    letI : Infinite (a.family.points b) := ⟨hf⟩
    let v : Fin (N+1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    exact Nat.not_succ_le_self N (bound _ (v.trans (Infinite.natEmbedding _)))
  letI := Fintype.ofFinite (a.family.points b)
  let e := (Fintype.equivFin (a.family.points b)).symm
  refine ⟨_, e, bound _ e.toEmbedding, ?_⟩
  intro large
  obtain ⟨down,valid,occ⟩ := fibreThreshold67 s h avoid (fun i => cost (some i))
    (fun i => cap (some i)) e.toEmbedding hb (fun i => lt_of_le_of_lt
      (Finset.le_sup (f := fun j : Fin n => cost (some j)) (Finset.mem_univ i)) large)
  refine ⟨valid,cap none _ occ,?_⟩
  intro j hj u
  exact ⟨fun i => e.apply_symm_apply (u i),
    down (List.ofFn (fun i => (e.symm (u i)).val)) (by simpa using hj)⟩

#print axioms allTuples109
end Q473Plus.Effect.FiniteProof
