import ProductRestriction120
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
namespace Cartier473
variable {S D : Scheme.{0}} [IsAffine S] {I : Type}
local notation "P" => S ⨯ projective I
set_option backward.isDefEq.respectTransparency false in
theorem productPower120 (d : D ⟶ P) (j k : I) (W : (P).affineOpens)
    (hj : W ≤ standard_open09 S j) (hk : W ≤ standard_open09 S k) (n : ℕ) :
    let a := (standard_open09 S j).1.ι.appLE W.1
      ((standard_open09 S j).1.ι ⁻¹ᵁ W.1) le_rfl
    let b := (standard_open09 S k).1.ι.appLE W.1
      ((standard_open09 S k).1.ι ⁻¹ᵁ W.1) le_rfl
    ∃ t : Γ((standard_open09 S j).1.toScheme, (standard_open09 S j).1.ι ⁻¹ᵁ W.1) ≅
      Γ((standard_open09 S k).1.toScheme, (standard_open09 S k).1.ι ⁻¹ᵁ W.1),
      a ≫ t.hom = b ∧
      Ideal.map t.hom.hom (Ideal.map a.hom ((d.ker.ideal W) ^ n)) =
        Ideal.map b.hom ((d.ker.ideal W) ^ n) := by
  intro a b
  letI : IsIso a := productRestriction120 j W.1 hj
  letI : IsIso b := productRestriction120 k W.1 hk
  let t := (asIso a).symm ≪≫ asIso b
  have ht : a ≫ t.hom = b := by
    change a ≫ inv a ≫ b = b
    rw [IsIso.hom_inv_id_assoc]
  refine ⟨t, ht, ?_⟩
  rw [Ideal.map_map]
  have eq : t.hom.hom.comp a.hom = b.hom := congrArg CommRingCat.Hom.hom ht
  rw [eq]
end Cartier473
