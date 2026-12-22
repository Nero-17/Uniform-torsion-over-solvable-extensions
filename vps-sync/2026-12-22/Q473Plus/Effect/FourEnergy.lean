import Q473Plus.Effect.DiscreteEnergy
import Q473Plus.Effect.RosatiMetricTables
namespace Q473Plus.Effect.Coleman
variable {R W : Type} [NormedRing R] [StarRing R] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
def realRosati (T : R →+ ℝ) : R →+ R →+ ℝ where
  toFun x :=
    { toFun := fun y => T (star x * y)
      map_zero' := by rw [mul_zero,map_zero]
      map_add' := by intro a b; rw [mul_add,map_add] }
  map_zero' := by ext y; change T (star (0:R) * y) = 0; rw [star_zero,zero_mul,map_zero]
  map_add' := by
    intro x y
    ext z
    change T (star (x+y) * z) = T (star x * z) + T (star y * z)
    rw [star_add,add_mul,map_add]

theorem realRosati_symm (T : R →+ ℝ) (inv : ∀ x, T (star x) = T x) (x y : R) :
    realRosati T x y = realRosati T y x := by
  change T (star x * y) = T (star y * x)
  simpa only [star_mul,star_star] using inv (star y * x)

def fourEmbedding (f : R →+ W) : (Fin 4 → R) →+ PiLp 2 (fun _ : Fin 4 => W) where
  toFun x := WithLp.toLp 2 fun i => f (x i)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

theorem four_norm (f : R →+ W) (h : ∀ x, ‖f x‖ = ‖x‖) (x : Fin 4 → R) :
    energy x = ‖fourEmbedding f x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun a : ℝ => a^2) (h (x i)).symm
end Q473Plus.Effect.Coleman
