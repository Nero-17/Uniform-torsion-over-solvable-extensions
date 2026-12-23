import Mathlib

namespace Q473.CE74.Adjoint2701A

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
local notation "E" => Module.End ℝ V

/-- The ambient positive form is the polarization with the Weil operator
already applied. Flat transport and the Hodge action act on endomorphisms
by algebra automorphisms. -/
theorem restriction_and_bracket (A : Submodule ℝ E)
    (closed : ∀ x y : A, (x.val * y.val - y.val * x.val) ∈ A)
    (P : E → E → ℝ) (pos : ∀ x : E, x ≠ 0 → 0 < P x x)
    (flat hodge : Set (E ≃ₐ[ℝ] E))
    (stable : ∀ g ∈ flat ∪ hodge, ∀ x : A, g x.val ∈ A) :
    (∀ x : A, x ≠ 0 → 0 < P x.val x.val) ∧
    ∃ B : A → A → A,
      (∀ x y, (B x y).val = x.val * y.val - y.val * x.val) ∧
      ∀ g, ∀ hg : g ∈ flat ∪ hodge, ∀ x y : A,
        g (B x y).val =
          (B ⟨g x.val, stable g hg x⟩ ⟨g y.val, stable g hg y⟩).val := by
  constructor
  · intro x hx
    exact pos x.val (fun h => hx (Subtype.ext h))
  · refine ⟨fun x y => ⟨_, closed x y⟩, fun _ _ => rfl, ?_⟩
    intro g hg x y
    change g (x.val * y.val - y.val * x.val) =
      g x.val * g y.val - g y.val * g x.val
    rw [map_sub, map_mul, map_mul]

end Q473.CE74.Adjoint2701A
