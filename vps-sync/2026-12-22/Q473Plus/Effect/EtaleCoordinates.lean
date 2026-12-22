import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.Etale.Kaehler
namespace Q473Plus.Effect.Payload
open KaehlerDifferential
variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R] {n : ℕ}

theorem etale_coordinates_extend (S : Type) [CommRing S] [Algebra K S] [Algebra R S]
    [IsScalarTower K R S] [Algebra.FormallyEtale R S]
    (t : KaehlerDifferential K R →ₗ[R] (Fin n → R)) :
    ∃ s : KaehlerDifferential K S →ₗ[S] (Fin n → S), ∀ x i,
      s (D K S (algebraMap R S x)) i = algebraMap R S (t (D K R x) i) := by
  let g : (Fin n → R) →ₗ[R] (Fin n → S) :=
    LinearMap.pi fun i => (Algebra.linearMap R S).comp (LinearMap.proj i)
  refine ⟨((g.comp t).liftBaseChange S).comp
    (tensorKaehlerEquivOfFormallyEtale K R S).symm.toLinearMap, fun x i => ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul]
  rfl

end Q473Plus.Effect.Payload
