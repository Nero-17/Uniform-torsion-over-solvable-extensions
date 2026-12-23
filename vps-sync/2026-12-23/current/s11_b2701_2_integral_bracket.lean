import Mathlib

namespace Q473.S11.IntegralBracket2701
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  (Λ : Submodule ℤ V) (A : LieIdeal ℚ (Module.End ℚ V))

def preserving : Submodule ℤ (Module.End ℚ V) where
  carrier := {f | ∀ x ∈ Λ, f x ∈ Λ}
  zero_mem' := fun _ _ => Λ.zero_mem
  add_mem' := fun hf hg x hx => Λ.add_mem (hf x hx) (hg x hx)
  smul_mem' := fun c _ hf x hx => Λ.smul_mem c (hf x hx)

def integral : Submodule ℤ (Module.End ℚ V) :=
  A.toSubmodule.restrictScalars ℤ ⊓ preserving Λ

theorem bracket {f g : Module.End ℚ V}
    (hf : f ∈ integral Λ A) (hg : g ∈ integral Λ A) :
    f.comp g - g.comp f ∈ integral Λ A := by
  constructor
  · have h : ⁅f, g⁆ ∈ A := A.lie_mem (x := f) (m := g) hg.1
    rw [Ring.lie_def] at h
    exact h
  · intro x hx
    exact Λ.sub_mem (hf.2 _ (hg.2 x hx)) (hg.2 _ (hf.2 x hx))

theorem conjugate (e : V ≃ₗ[ℚ] V)
    (h : ∀ x ∈ Λ, e x ∈ Λ) (hi : ∀ x ∈ Λ, e.symm x ∈ Λ)
    (ha : ∀ f ∈ A, e.conj f ∈ A) (hai : ∀ f ∈ A, e.symm.conj f ∈ A)
    {f : Module.End ℚ V} (hf : f ∈ integral Λ A) :
    e.conj f ∈ integral Λ A ∧ e.symm.conj f ∈ integral Λ A := by
  exact ⟨⟨ha f hf.1, fun x hx => h _ (hf.2 _ (hi x hx))⟩,
    ⟨hai f hf.1, fun x hx => hi _ (hf.2 _ (h x hx))⟩⟩

end Q473.S11.IntegralBracket2701
