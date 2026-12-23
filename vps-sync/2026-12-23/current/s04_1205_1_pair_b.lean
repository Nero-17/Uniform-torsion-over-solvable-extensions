import Mathlib

namespace Q473.CE74.Pair1205B
open Module.End

/-- Irreducibility restricted to finite covers by projective linear subspaces.
The set S consists of nonzero representatives. -/
theorem scalar_of_same_action {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : Set V) (hne : S.Nonempty) (hnz : ∀ x ∈ S, x ≠ 0)
    (hirr : ∀ (ι : Type) [Finite ι] (L : ι → Submodule K V),
      (∀ x ∈ S, ∃ i, x ∈ L i) → ∃ i, ∀ x ∈ S, x ∈ L i)
    (hspan : Submodule.span K S = ⊤)
    (A B : V ≃ₗ[K] V) (hsame : ∀ x ∈ S, ∃ c : K, A x = c • B x) :
    ∃ c : K, c ≠ 0 ∧ ∀ x, A x = c • B x := by
  classical
  let T : Module.End K V := (A.trans B.symm).toLinearMap
  let L : T.Eigenvalues → Submodule K V := fun c => eigenspace T c.val
  have cover : ∀ x ∈ S, ∃ i, x ∈ L i := by
    intro x hx
    obtain ⟨c, hc⟩ := hsame x hx
    have hm : x ∈ eigenspace T c := by
      apply mem_eigenspace_iff.mpr
      change B.symm (A x) = c • x
      rw [hc, map_smul, B.symm_apply_apply]
    have he : T.HasEigenvalue c := by
      change eigenspace T c ≠ ⊥
      intro h
      rw [h] at hm
      exact hnz x hx (by simpa using hm)
    exact ⟨⟨c, he⟩, hm⟩
  obtain ⟨i, hi⟩ := hirr T.Eigenvalues L cover
  have ht : (⊤ : Submodule K V) ≤ L i := by
    rw [← hspan]
    exact Submodule.span_le.mpr (fun x hx => hi x hx)
  have hall : ∀ x, A x = i.val • B x := by
    intro x
    have hm : x ∈ eigenspace T i.val := ht (by simp)
    have h : B.symm (A x) = i.val • x := mem_eigenspace_iff.mp hm
    simpa only [B.apply_symm_apply, map_smul] using congrArg B h
  refine ⟨i.val, ?_, hall⟩
  intro hzero
  obtain ⟨x, hx⟩ := hne
  apply hnz x hx
  apply A.injective
  rw [hall, hzero, zero_smul, map_zero]

end Q473.CE74.Pair1205B
