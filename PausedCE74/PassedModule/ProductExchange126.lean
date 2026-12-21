import ProductNatural126
import ProductPower120
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
namespace Cartier473
variable {S D : Scheme.{0}} [IsAffine S] {I : Type}
local notation "P" => S ⨯ projective I

set_option backward.isDefEq.respectTransparency false in
theorem productExchange126 (d : D ⟶ P) (j k : I) (U V : (P).affineOpens)
    (hj : U ≤ standard_open09 S j) (hk : U ≤ standard_open09 S k)
    (h : V ≤ U) (n : ℕ) :
    let a := (standard_open09 S j).1.ι
    let b := (standard_open09 S k).1.ι
    let r := restrictInverse126 a (show V.1 ≤ U.1 from h)
    let s := restrictInverse126 b (show V.1 ≤ U.1 from h)
    let J := Ideal.map (a.app U.1).hom (d.ker.ideal U)
    ∃ (t : Γ((standard_open09 S j).1.toScheme, a ⁻¹ᵁ U.1) ≅
           Γ((standard_open09 S k).1.toScheme, b ⁻¹ᵁ U.1))
      (u : Γ((standard_open09 S j).1.toScheme, a ⁻¹ᵁ V.1) ≅
           Γ((standard_open09 S k).1.toScheme, b ⁻¹ᵁ V.1)),
      a.app U.1 ≫ t.hom = b.app U.1 ∧ a.app V.1 ≫ u.hom = b.app V.1 ∧
      t.hom ≫ s = r ≫ u.hom ∧
      Ideal.map s.hom ((Ideal.map t.hom.hom J) ^ n) =
        Ideal.map u.hom.hom ((Ideal.map r.hom J) ^ n) := by
  intro a b r s J
  obtain ⟨t, ht, _⟩ := productPower120 d j k U hj hk n
  obtain ⟨u, hu, _⟩ := productPower120 d j k V (h.trans hj) (h.trans hk) n
  rw [fullInverse126, fullInverse126] at ht hu
  change a.app U.1 ≫ t.hom = b.app U.1 at ht
  change a.app V.1 ≫ u.hom = b.app V.1 at hu
  have ha := productNatural126 a (show V.1 ≤ U.1 from h)
  have hb := productNatural126 b (show V.1 ≤ U.1 from h)
  rw [fullInverse126, fullInverse126] at ha hb
  let w := (P).presheaf.map (homOfLE (show V.1 ≤ U.1 from h)).op
  change a.app U.1 ≫ r = w ≫ a.app V.1 at ha
  change b.app U.1 ≫ s = w ≫ b.app V.1 at hb
  have hi : IsIso (a.app U.1) := by
    rw [← fullInverse126]
    exact productRestriction120 j U.1 hj
  have e : t.hom ≫ s = r ≫ u.hom := by
    apply (cancel_epi (a.app U.1)).mp
    rw [← Category.assoc, ht, hb, ← Category.assoc (a.app U.1) r, ha, Category.assoc, hu]
  exact ⟨t, u, ht, hu, e, commutePower126 t.hom u.hom r s e J n⟩
end Cartier473
