import ExactJoinLie19NoLineDetect
import Q473Plus.Lie.PrimaryPrecision
import Q473Plus.Lie.NoLineDetect
namespace Q473Plus.Lie.Grid.Model
open Greenberg

def greenbergPrimaryExponent (theory : ∀ r, Decomposition r)
    (C : ℕ → ℕ → ℕ) (D g d h p : ℕ) : ℕ :=
  greenbergFastBound theory (2*g) * primaryDepth C D g d p * 2^h

theorem greenbergPrimaryExponent_formula (theory : ∀ r, Decomposition r)
    (C : ℕ → ℕ → ℕ) (D g d h p : ℕ) :
    greenbergPrimaryExponent theory C D g d h p =
      rankBound theory ((2*g)^2) * greenbergRepBound (2*g) * (1 + (2*(2*g)^2 + 12)) *
        (2 + Nat.log p (C (2*g^2) (d*p^(2*(2*g)^2))) + Nat.log p D) * 2^h := rfl
end Q473Plus.Lie.Grid.Model

