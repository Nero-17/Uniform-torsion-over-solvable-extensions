import Mathlib

noncomputable section
namespace Q473Plus.Surface778.Reduction

def form (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun x y : Fin 4 → R => x 0 * y 2 + x 1 * y 3 - (x 2 * y 0 + x 3 * y 1))
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem alt {R : Type*} [CommRing R] (x : Fin 4 → R) : form R x x = 0 := by
  change x 0 * x 2 + x 1 * x 3 - (x 2 * x 0 + x 3 * x 1) = 0
  ring

variable (ℓ : ℕ) [Fact ℓ.Prime]

def r : PadicInt ℓ →+* ZMod ℓ := PadicInt.toZMod

def p : (Fin 4 → PadicInt ℓ) →+ (Fin 4 → ZMod ℓ) where
  toFun x i := r ℓ (x i)
  map_zero' := by funext i; exact map_zero (r ℓ)
  map_add' x y := by funext i; exact map_add (r ℓ) (x i) (y i)

theorem hr : Function.Surjective (r ℓ) := by
  intro b
  exact ⟨(b.val : PadicInt ℓ), (map_natCast (r ℓ) b.val).trans (ZMod.natCast_zmod_val b)⟩

theorem hp : Function.Surjective (p ℓ) := by
  intro w
  choose x hx using fun i => hr ℓ (w i)
  exact ⟨x, funext hx⟩

theorem hs (a : PadicInt ℓ) (x : Fin 4 → PadicInt ℓ) :
    p ℓ (a • x) = r ℓ a • p ℓ x := by
  funext i
  exact map_mul (r ℓ) a (x i)

theorem hb (x y : Fin 4 → PadicInt ℓ) :
    r ℓ (form (PadicInt ℓ) x y) = form (ZMod ℓ) (p ℓ x) (p ℓ y) := by
  change r ℓ (x 0 * y 2 + x 1 * y 3 - (x 2 * y 0 + x 3 * y 1)) =
    r ℓ (x 0) * r ℓ (y 2) + r ℓ (x 1) * r ℓ (y 3) -
      (r ℓ (x 2) * r ℓ (y 0) + r ℓ (x 3) * r ℓ (y 1))
  rw [map_sub, map_add, map_add, map_mul, map_mul, map_mul, map_mul]

end Q473Plus.Surface778.Reduction
