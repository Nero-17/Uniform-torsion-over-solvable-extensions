import Q473Plus.Effect.FractionDimension
import Q473Plus.Effect.AdjoinLiftFinite
namespace Q473Plus.Effect.RelativeConstants
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option maxHeartbeats 2200000
theorem lift_generic_dim {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] (inj : Function.Injective (algebraMap R S))
    (r : R) (s : S) (hs : s ≠ 0) (q : Polynomial (Localization.Away r))
    (i : Localization.Away r →+* Localization.Away s)
    (hi : i.comp (algebraMap R _) = (algebraMap S _).comp (algebraMap R S))
    (w : Localization.Away s) (h : q.eval₂ i w = 0)
    (K C : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Field C]
    [Algebra (AdjoinRoot q) C] [IsFractionRing (AdjoinRoot q) C] :
    letI := (AdjoinRoot.lift i w h).toAlgebra
    ringKrullDim (Localization.Away s ⊗[AdjoinRoot q] C) ≤ ringKrullDim (S ⊗[R] K) := by
  letI := (AdjoinRoot.lift i w h).toAlgebra
  let T := AdjoinRoot q
  let D := Localization.Away s
  let ψ := (algebraMap (Localization.Away r) T).comp (algebraMap R (Localization.Away r))
  letI := ψ.toAlgebra
  have comm (x : R) : algebraMap S D (algebraMap R S x) = algebraMap T D (algebraMap R T x) := by
    exact ((DFunLike.congr_fun hi x).symm.trans
      (DFunLike.congr_fun (AdjoinRoot.lift_comp_of h) (algebraMap R (Localization.Away r) x)).symm)
  have inc : Function.Injective (algebraMap R T) := by
    intro x y eq
    apply inj
    apply IsLocalization.injective D (show Submonoid.powers s ≤ nonZeroDivisors S from powers_le_nonZeroDivisors_of_noZeroDivisors hs)
    rw [comm,comm,eq]
  have : IsDomain T := Function.Injective.isDomain (algebraMap T C) (IsFractionRing.injective T C)
  exact generic_dim_over_localized_extension R S K T D C (Submonoid.powers s) inc comm
#print axioms lift_generic_dim
end Q473Plus.Effect.RelativeConstants
