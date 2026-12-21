import ReductionThree99

namespace Q473Plus.Lie.Grid.Model
open Matrix

theorem level_frame_fixed_native01 {d : ℕ} {G T : Type*} [Group G] [Finite G]
    (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[3])ˣ) (faithful : Function.Injective τ)
    (ρ : G →* Equiv.Perm T) (f : (Fin d → ZMod 3) ≃ T)
    (compat : ∀ g x, ρ g (f x) =
      f (((PadicInt.toZModPow (p := 3) 1).mapMatrix (τ g).val).mulVec x))
    (g : G) (fixed : ∀ x, ρ g (f x) = f x) : g = 1 := by
  apply faithful
  rw [map_one]
  apply finite_reduction_three99 τ g (isOfFinOrder_of_finite g)
  apply Matrix.ext
  intro i j
  have e := f.injective ((compat g (Pi.single j 1)).symm.trans (fixed _))
  have entry := congrFun e i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using entry

end Q473Plus.Lie.Grid.Model
