import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Flat.Basic

namespace Q473Plus
open KaehlerDifferential

theorem period25_separable_differentials
    (k K L : Type*) [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [Algebra.IsSeparable K L] {ι : Type*} (x : ι → K)
    (h : LinearIndependent K (fun i => D k K (x i))) :
    LinearIndependent L (fun i => D k L (algebraMap K L (x i))) := by
  letI : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  let e := tensorKaehlerEquivOfFormallyEtale k K L
  have he := (Module.Flat.linearIndependent_one_tmul (S := L) h).map'
    e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have eqn : (fun i => D k L (algebraMap K L (x i))) =
      e.toLinearMap ∘ (fun i => TensorProduct.tmul K (1 : L) (D k K (x i))) := by
    funext i
    exact (e.symm_apply_eq.mp
      (tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k K L (x i)))
  rw [eqn]
  exact he

end Q473Plus
