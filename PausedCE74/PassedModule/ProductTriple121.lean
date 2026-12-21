import ProductPower120
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
namespace Cartier473
variable {S D : Scheme.{0}} [IsAffine S] {I : Type}
local notation "P" => S ⨯ projective I

set_option backward.isDefEq.respectTransparency false in
theorem productTriple121 (d : D ⟶ P) (j k l : I) (W : (P).affineOpens)
    (hj : W ≤ standard_open09 S j) (hk : W ≤ standard_open09 S k)
    (hl : W ≤ standard_open09 S l) (n : ℕ) :
    let R := fun a : I => Γ((standard_open09 S a).1.toScheme, (standard_open09 S a).1.ι ⁻¹ᵁ W.1)
    let f := fun a : I => (standard_open09 S a).1.ι.appLE W.1
      ((standard_open09 S a).1.ι ⁻¹ᵁ W.1) le_rfl
    let J := fun a : I => Ideal.map (f a).hom ((d.ker.ideal W) ^ n)
    ∃ (t : R j ≅ R k) (u : R k ≅ R l) (v : R j ≅ R l),
      f j ≫ t.hom = f k ∧ f k ≫ u.hom = f l ∧ f j ≫ v.hom = f l ∧
      t.hom ≫ u.hom = v.hom ∧
      Ideal.map u.hom.hom (Ideal.map t.hom.hom (J j)) = J l ∧
      Ideal.map v.hom.hom (J j) = J l := by
  intro R f J
  obtain ⟨t, ht, it⟩ := productPower120 d j k W hj hk n
  obtain ⟨u, hu, iu⟩ := productPower120 d k l W hk hl n
  obtain ⟨v, hv, iv⟩ := productPower120 d j l W hj hl n
  letI : IsIso (f j) := productRestriction120 j W.1 hj
  refine ⟨t, u, v, ht, hu, hv, ?_, ?_, iv⟩
  · apply (cancel_epi (f j)).mp
    change f j ≫ t.hom = f k at ht
    change f k ≫ u.hom = f l at hu
    change f j ≫ v.hom = f l at hv
    rw [← Category.assoc, ht, hu, hv]
  · exact (congrArg (Ideal.map u.hom.hom) it).trans iu
end Cartier473
