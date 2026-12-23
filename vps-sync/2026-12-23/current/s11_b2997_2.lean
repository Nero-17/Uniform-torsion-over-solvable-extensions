import Mathlib

namespace Q473.CE74.Zarhin2997

/-- All varieties, polarizations and points are over the same fixed field.
The polarized family and Zarhin's theorem are external inputs. -/
theorem fourthPower_in_family
    {V : Type*} (dual : V → V) (prod : V → V → V)
    (dim : V → ℕ) (principal : V → Prop)
    (Point : ℕ → Type*) (fiber : ∀ n, Point n → V) (Iso : V → V → Prop)
    (dual_dim : ∀ X, dim (dual X) = dim X)
    (prod_dim : ∀ X Y, dim (prod X Y) = dim X + dim Y)
    (zarhin : ∀ X, let B := prod X (dual X);
                    principal (prod (prod B B) (prod B B)))
    (covers : ∀ n X, dim X = n → principal X → ∃ t : Point n, Iso (fiber n t) X)
    (A D : V) (g : ℕ) (hA : dim A = g) (hD : D = dual A) :
    let B := prod A D
    let Z := prod (prod B B) (prod B B)
    dim D = g ∧ dim Z = 8 * g ∧ principal Z ∧
      ∃ t : Point (8 * g), Iso (fiber (8 * g) t) Z := by
  subst D
  dsimp only
  have hd : dim (dual A) = g := (dual_dim A).trans hA
  have hz : dim (prod (prod (prod A (dual A)) (prod A (dual A)))
      (prod (prod A (dual A)) (prod A (dual A)))) = 8 * g := by
    simp only [prod_dim, hd, hA]
    omega
  exact ⟨hd, hz, zarhin A, covers _ _ hz (zarhin A)⟩

end Q473.CE74.Zarhin2997
