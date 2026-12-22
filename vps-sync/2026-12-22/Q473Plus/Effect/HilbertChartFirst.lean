import Q473Plus.Effect.HilbertChartBasis

namespace Q473Plus.Effect.Atlas.Query
open Module

theorem hilbert_chart_first {K I V : Type} [Field K] [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {q : ℕ}
    (π : (I → K) →ₗ[K] V) (surj : Function.Surjective π) (dim : finrank K V = q)
    (code : (Fin q → I) → ℕ) (inj : Function.Injective code) :
    ∃ (pick : Fin q → I) (B : Basis (Fin q) K V) (coords : I → Fin q → K),
      Function.Injective pick ∧
      (∀ j, B j = π (Pi.single (pick j) 1)) ∧
      (∀ i, ∑ j, coords i j • B j = π (Pi.single i 1)) ∧
      (∀ j k, coords (pick j) k = if j = k then 1 else 0) ∧
      (∀ u : Fin q → I, LinearIndependent K (fun j => π (Pi.single (u j) 1)) →
        code pick ≤ code u) ∧
      (∀ u : Fin q → I, code u = code pick → ∀ d : I → Fin q → K,
        (∀ i, ∑ j, d i j • π (Pi.single (u j) 1) = π (Pi.single i 1)) →
        u = pick ∧ d = coords) := by
  classical
  let v := fun i : I => π (Pi.single i 1)
  let P := fun n : ℕ => ∃ u : Fin q → I, code u = n ∧ LinearIndependent K (v ∘ u)
  have ex : ∃ n, P n := by
    obtain ⟨u,b,_,_,hb,_,_⟩ := hilbert_chart_basis π surj dim
    refine ⟨code u,u,rfl,?_⟩
    rw [show v ∘ u = ⇑b from (funext hb).symm]
    exact b.linearIndependent
  obtain ⟨pick,he,li⟩ := Nat.find_spec ex
  let B := basisOfLinearIndependentOfCardEqFinrank' (v ∘ pick) li
    (show Fintype.card (Fin q) = finrank K V by simp [dim])
  have hb (j : Fin q) : B j = v (pick j) := by
    unfold B
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank',Function.comp_apply]
  let coords := fun i j => B.repr (v i) j
  have hc (i : I) : ∑ j, coords i j • B j = v i := B.sum_repr (v i)
  refine ⟨pick,B,coords,?_,hb,hc,?_,?_,?_⟩
  · intro i j h
    apply B.injective
    rw [hb,hb,h]
  · intro j k
    change B.repr (v (pick j)) k = _
    rw [← hb j]
    simp [Finsupp.single_apply,eq_comm]
  · intro u hu
    rw [he]
    exact Nat.find_min' ex ⟨u,rfl,hu⟩
  · intro u hu d hd
    have eu := inj hu
    subst u
    refine ⟨rfl,?_⟩
    funext i j
    apply sub_eq_zero.mp
    apply Fintype.linearIndependent_iff.mp B.linearIndependent
      (fun k => d i k - coords i k) _ j
    simp only [sub_smul,Finset.sum_sub_distrib,hc]
    have hd' : ∑ k, d i k • B k = v i := by
      simp only [hb]
      exact hd i
    rw [hd', sub_self]

end Q473Plus.Effect.Atlas.Query

