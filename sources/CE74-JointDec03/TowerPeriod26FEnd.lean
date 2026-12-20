import TowerPeriod25KS

namespace Q473Plus.Cad

variable {R G W : Type*} [CommRing R] [Group G]
  [AddCommGroup W] [Module R W]

def frameCommutant (τ : G →* (W ≃ₗ[R] W)) : Subalgebra R (Module.End R W) where
  carrier := {f | ∀ g w, f (τ g w) = τ g (f w)}
  add_mem' := by
    intro a b ha hb g w
    change a (τ g w) + b (τ g w) = τ g (a w + b w)
    rw [ha g w, hb g w, map_add]
  mul_mem' := by
    intro a b ha hb g w
    change a (b (τ g w)) = τ g (a (b w))
    rw [hb g w, ha g (b w)]
  zero_mem' := by
    intro g w
    exact (map_zero (τ g)).symm
  one_mem' := by intro g w; rfl
  algebraMap_mem' := by
    intro r g w
    change r • τ g w = τ g (r • w)
    exact (map_smul (τ g) r w).symm

theorem frameCommutantFinite [IsNoetherianRing R] [Module.Finite R W]
    (τ : G →* (W ≃ₗ[R] W)) :
    Module.Finite R (frameCommutant τ) := by
  change Module.Finite R (frameCommutant τ).toSubmodule
  infer_instance

theorem frameResidueArtinian [IsNoetherianRing R] [Module.Finite R W]
    (τ : G →* (W ≃ₗ[R] W))
    {k B : Type*} [Field k] [Ring B] [Algebra R k] [Algebra k B]
    [Algebra R B] [IsScalarTower R k B]
    (π : frameCommutant τ →ₐ[R] B) (surj : Function.Surjective π) :
    IsArtinian k B := by
  letI := frameCommutantFinite τ
  letI : Module.Finite R B := Module.Finite.of_surjective π.toLinearMap surj
  letI : Module.Finite k B := Module.Finite.of_restrictScalars_finite R k B
  infer_instance

end Q473Plus.Cad
