import Mathlib
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {K J : Type} [Field K] {a d : ℕ}

theorem chart_monomial_basis (e : Fin a ≃ {s : J →₀ ℕ // s.degree = d}) :
    ∃ L : (Fin a → K) ≃ₗ[K] ↥(homogeneousSubmodule J K d),
      ∀ i, (L (Pi.single i 1)).val = monomial (e i).val 1 := by
  classical
  let B := homogeneousSubmodule J K d
  let L : B →ₗ[K] (Fin a → K) :=
    { toFun := fun p i => p.val.coeff (e i).val
      map_add' := by intro p q; funext i; simp
      map_smul' := by intro a p; funext i; simp }
  have eq (i) : L ⟨monomial (e i).val 1,isHomogeneous_monomial _ (e i).property⟩ =
      Pi.single i 1 := by
    funext j
    change (monomial (e i).val (1 : K)).coeff (e j).val = _
    by_cases h : i = j
    · subst j; simp
    · have ne : (e i).val ≠ (e j).val := fun he => h (e.injective (Subtype.ext he))
      simp [coeff_monomial,ne,ne.symm,Pi.single_apply,h,Ne.symm h]
  have inj : Function.Injective L := by
    intro p q h
    apply Subtype.ext
    ext s
    by_cases hs : s.degree = d
    · obtain ⟨i,hi⟩ := e.surjective ⟨s,hs⟩
      have he : (e i).val = s := congrArg Subtype.val hi
      rw [← he]
      exact congrFun h i
    · rw [IsHomogeneous.coeff_eq_zero p.property hs,IsHomogeneous.coeff_eq_zero q.property hs]
  have sur : Function.Surjective L := by
    intro v
    refine ⟨∑ i, v i • (⟨monomial (e i).val 1,isHomogeneous_monomial _ (e i).property⟩ : B),?_⟩
    simp only [map_sum,map_smul,eq]
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  let F := LinearEquiv.ofBijective L ⟨inj,sur⟩
  refine ⟨F.symm,fun i => ?_⟩
  have h : F.symm (Pi.single i 1) =
      (⟨monomial (e i).val 1,isHomogeneous_monomial _ (e i).property⟩ : B) :=
    F.symm_apply_eq.mpr (eq i).symm
  exact congrArg Subtype.val h
end Q473Plus.Effect.Atlas.Query


