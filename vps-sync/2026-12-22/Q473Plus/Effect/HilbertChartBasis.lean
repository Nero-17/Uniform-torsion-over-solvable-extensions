import Mathlib

namespace Q473Plus.Effect.Atlas.Query
open Module

theorem hilbert_chart_basis {K I V : Type} [Field K] [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {q : ℕ}
    (π : (I → K) →ₗ[K] V) (surj : Function.Surjective π) (dim : finrank K V = q) :
    ∃ (pick : Fin q → I) (B : Basis (Fin q) K V) (coords : I → Fin q → K),
      Function.Injective pick ∧
      (∀ j, B j = π (Pi.single (pick j) 1)) ∧
      (∀ i, ∑ j, coords i j • B j = π (Pi.single i 1)) ∧
      (∀ j k, coords (pick j) k = if j = k then 1 else 0) := by
  classical
  let v := fun i : I => π (Pi.single i 1)
  have full : Submodule.span K (Set.range v) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := surj y
    have hx : ∑ i, x i • (Pi.single i 1 : I → K) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← hx, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (show v i ∈ Set.range v from ⟨i,rfl⟩))
  obtain ⟨s,sub,span,li⟩ := exists_linearIndependent K (Set.range v)
  have hs : ⊤ ≤ Submodule.span K (Set.range ((↑) : s → V)) := by
    rw [Subtype.range_coe,span,full]
  let b := Basis.mk li hs
  letI : Fintype s := FiniteDimensional.fintypeBasisIndex b
  let a := Fintype.equivOfCardEq (show Fintype.card (Fin q) = Fintype.card s by
    rw [Fintype.card_fin, ← dim, finrank_eq_card_basis b])
  choose pick hp using fun i => sub (a i).property
  let B := b.reindex a.symm
  have hb (j : Fin q) : B j = v (pick j) := by
    rw [hp j]
    simp [B,b,Basis.reindex_apply]
  refine ⟨pick,B,fun i j => B.repr (v i) j,?_,hb,fun i => B.sum_repr (v i),?_⟩
  · intro i j h
    apply B.injective
    rw [hb,hb,h]
  · intro j k
    change B.repr (v (pick j)) k = _
    rw [← hb j]
    simp [Finsupp.single_apply, eq_comm]

end Q473Plus.Effect.Atlas.Query



