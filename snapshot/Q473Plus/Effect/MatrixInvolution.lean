import Q473Plus.Effect.ProductBetti
import Q473Plus.Effect.EffectiveFaith
open scoped TensorProduct
namespace Q473Plus.Effect.RankTables
open Matrix Module
variable {R E S V : Type} [Ring R] [StarRing R] [Ring E] [StarRing E]
  [AddCommGroup V] [Module ℚ V] [Module R V] [SMulCommClass R ℚ V]
  [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
theorem matrix_involution (U : Subring E) (L : Subring R) (hs : ∀ z ∈ L, star z ∈ L)
    (ι : U →+* Matrix (Fin 4) (Fin 4) R)
    (lift : ∀ M : Matrix (Fin 4) (Fin 4) R, (∀ i j, M i j ∈ L) → ∃ x, ι x = M)
    (integral : ∀ x i j, ι x i j ∈ L)
    (etr : E →+ ℤ) (epos : ∀ y : E, y ≠ 0 → 0 < etr (star y * y))
    (b : V →ₗ[ℚ] Dual ℚ V) (nd : Function.Injective b)
    (rosati : ∀ (a : R) x y, b (a • x) y = b x (star a • y))
    (form : S →ₗ[ℝ] Dual ℝ S)
    (op : E →+* Module.End ℝ S) (agree : ∀ y, LinearMap.trace ℝ S (op y) = (etr y : ℝ))
    (realAdj : ∀ a x y, form (op a x) y = form x (op (star a) y))
    (comparison : (ℝ ⊗[ℚ] (Fin 4 → V)) ≃ₗ[ℝ] S)
    (pair : ∀ x y, form (comparison (1 ⊗ₜ[ℚ] x)) (comparison (1 ⊗ₜ[ℚ] y)) = (fourPair b x y : ℝ))
    (naturality : ∀ (a : U) x, op a.val (comparison (1 ⊗ₜ[ℚ] x)) =
      comparison (1 ⊗ₜ[ℚ] (fourRep R V (ι a) x)))
    (a c : U) (h : c.val = star a.val) : ι c = (ι a)ᴴ := by
  obtain ⟨d,hd⟩ := lift (ι a)ᴴ (fun i j => hs _ (integral a j i))
  suffices c.val = d.val by rw [show c = d from Subtype.ext this,hd]
  apply effective_faith etr epos op agree comparison
  intro x
  rw [naturality,naturality,hd]
  apply congrArg comparison
  apply congrArg (fun y : Fin 4 → V => (1 : ℝ) ⊗ₜ[ℚ] y)
  have he (y) : fourPair b (fourRep R V (ι c) x) y = fourPair b x (fourRep R V (ι a) y) := by
    apply Rat.cast_injective (α := ℝ)
    rw [← pair,← pair,← naturality,← naturality,realAdj,h,star_star]
  have he' (y) : fourPair b (fourRep R V (ι a)ᴴ x) y = fourPair b x (fourRep R V (ι a) y) := by
    change ∑ i, b (fourRep R V (ι a)ᴴ x i) (y i) = ∑ j, b (x j) (fourRep R V (ι a) y j)
    simp only [fourRep_apply,map_sum,LinearMap.sum_apply,conjTranspose_apply,rosati,star_star]
    rw [Finset.sum_comm]
  funext i
  apply nd
  ext z
  have ht := (he (Pi.single i z)).trans (he' (Pi.single i z)).symm
  simpa [fourPair,Pi.single_apply,apply_ite] using ht
end Q473Plus.Effect.RankTables
