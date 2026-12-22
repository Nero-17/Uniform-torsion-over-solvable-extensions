import Q473Plus.LevelProduct
namespace Q473Plus
open Cad MvPolynomial
variable {G J : Type} [Group G] [Fintype G] (R : J → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, Algebra.FiniteType ℚ (R i)]
    (σ : ∀ i, G →* (R i ≃ₐ[ℚ] R i))
noncomputable def levelRefinement : RegularRefinement (fun i => MvPolynomial G (R i))
    (fun i => polynomialAction (σ i)) (fun _ => X) := by
  let : ∀ i, Algebra.FiniteType ℚ (MvPolynomial G (R i)) :=
    fun i => Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℚ (R i)) inferInstance
  exact (regular_refinement _ _ _ (fun i => polynomialAction_X (σ i))).some
noncomputable abbrev levelQuotient (j : (levelRefinement R σ).Index) :=
  ↥(invariantAlgebra ((levelRefinement R σ).action j))
theorem levelQuotient_finite (j : (levelRefinement R σ).Index) :
    Algebra.FiniteType ℚ (levelQuotient R σ j) ∧
      Module.Finite (levelQuotient R σ j) ((levelRefinement R σ).ring j) := by
  let : Algebra.FiniteType ℚ (MvPolynomial G (R j.1)) := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℚ (R j.1)) inferInstance
  let : Algebra.FiniteType ℚ ((levelRefinement R σ).ring j) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℚ (MvPolynomial G (R j.1))) inferInstance
  exact invariant_finite _
theorem levelQuotient_index [Finite J] : Finite (levelRefinement R σ).Index := by
  unfold RegularRefinement.Index
  infer_instance
end Q473Plus
