import Mathlib

namespace Q473Plus.Effect.RankTables

variable {G : Type*} [AddCommGroup G] [Finite G]

theorem k05_right_inverse (f g : G →+ G) (h : Function.LeftInverse g f) :
    Function.RightInverse g f := by
  intro x
  obtain ⟨y, rfl⟩ := (Finite.injective_iff_surjective.mp h.injective) x
  exact congrArg f (h y)

def k05_level_equiv (f g : G →+ G) (h : Function.LeftInverse g f) : G ≃+ G where
  toFun := f
  invFun := g
  left_inv := h
  right_inv := k05_right_inverse f g h
  map_add' := f.map_add

theorem k05_level_equiv_equivariant {Γ : Type*} [SMul Γ G]
    (f g : G →+ G) (h : Function.LeftInverse g f)
    (hf : ∀ (σ : Γ) (x : G), f (σ • x) = σ • f x) :
    (∀ (σ : Γ) (x : G), k05_level_equiv f g h (σ • x) =
      σ • k05_level_equiv f g h x) ∧
    (∀ (σ : Γ) (x : G), (k05_level_equiv f g h).symm (σ • x) =
      σ • (k05_level_equiv f g h).symm x) := by
  refine ⟨hf, ?_⟩
  intro σ x
  change g (σ • x) = σ • g x
  apply h.injective
  rw [k05_right_inverse f g h (σ • x), hf σ (g x), k05_right_inverse f g h x]

theorem k05_inverse_on_points {Γ V : Type*} [SMul Γ V]
    (v : G → V) (stable : ∀ (σ : Γ) (x : G), ∃ y : G, σ • v x = v y)
    (f g : G →+ G) (h : Function.LeftInverse g f)
    (hf : ∀ (σ : Γ) (x y : G), σ • v x = v y → σ • v (f x) = v (f y))
    (inj : Function.Injective v) :
    ∀ (σ : Γ) (x y : G), σ • v x = v y →
      σ • v ((k05_level_equiv f g h).symm x) =
        v ((k05_level_equiv f g h).symm y) := by
  intro σ x y hxy
  change σ • v (g x) = v (g y)
  obtain ⟨z, hz⟩ := stable σ (g x)
  have he := hf σ (g x) z hz
  rw [k05_right_inverse f g h x, hxy] at he
  have hy : y = f z := inj he
  rw [hz, hy, h z]

end Q473Plus.Effect.RankTables
