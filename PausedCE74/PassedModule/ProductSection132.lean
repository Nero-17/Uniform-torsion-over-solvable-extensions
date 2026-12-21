import ProductQuotient132
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
namespace Cartier473
variable {S D : Scheme.{0}} [IsAffine S] {I : Type}
local notation "P" => S ⨯ projective I

set_option backward.isDefEq.respectTransparency false in
theorem productSection132 (d : D ⟶ P) (j k : I) (U V : (P).affineOpens)
    (hj : U ≤ standard_open09 S j) (hk : U ≤ standard_open09 S k)
    (h : V ≤ U) (n : ℕ) :
    let a := (standard_open09 S j).1.ι
    let b := (standard_open09 S k).1.ι
    let A := fun W : (P).affineOpens =>
      Γ((standard_open09 S j).1.toScheme, a ⁻¹ᵁ W.1) ⧸ inversePower130 a d W n
    let B := fun W : (P).affineOpens =>
      Γ((standard_open09 S k).1.toScheme, b ⁻¹ᵁ W.1) ⧸ inversePower130 b d W n
    ∃ (t : A U ≃+* B U) (u : A V ≃+* B V),
      ∀ (x : A U) (y : B U), y = t x →
        ∃! z : A V, z = inverseQuotient130 a d h n x ∧
          u z = inverseQuotient130 b d h n y := by
  intro a b A B
  obtain ⟨t,u,hf,_⟩ := productQuotient132 d j k U V hj hk h n
  refine ⟨t,u,?_⟩
  intro x y hy
  subst y
  exact ⟨inverseQuotient130 a d h n x, ⟨rfl, (hf x).symm⟩, fun _ hz => hz.1⟩
end Cartier473
