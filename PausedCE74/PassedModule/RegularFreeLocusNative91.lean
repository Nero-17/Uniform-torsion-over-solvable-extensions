import Mathlib
namespace Q473Plus.Lie.Grid.Model

def regularFree91 (F E : Type) [Group F] : Set (F → E) :=
  {v | ∀ u : F, (∀ x, v (u*x) = v x) → u = 1}

variable {F E : Type} [Group F]

def shiftFree91 (v : ↥(regularFree91 F E)) (u : F) : ↥(regularFree91 F E) := by
  refine ⟨fun x => v.val (u*x), ?_⟩
  intro h hh
  have z : u * h * u⁻¹ = 1 := by
    apply v.property
    intro x
    have hx : v.val (u*(h*(u⁻¹*x))) = v.val (u*(u⁻¹*x)) := hh (u⁻¹*x)
    simpa only [mul_assoc,mul_inv_cancel_left] using hx
  have eq : u * h = u * 1 := by
    calc
      u * h = (u * h * u⁻¹) * u := by rw [mul_assoc,inv_mul_cancel,mul_one]
      _ = u * 1 := by rw [z,one_mul,mul_one]
  exact mul_left_cancel eq

def postFree91 {D : Type} (f : E → D) (inj : Function.Injective f)
    (v : ↥(regularFree91 F E)) : ↥(regularFree91 F D) :=
  ⟨fun x => f (v.val x), fun u hu => v.property u (fun x => inj (hu x))⟩

#print axioms shiftFree91
#print axioms postFree91
end Q473Plus.Lie.Grid.Model
