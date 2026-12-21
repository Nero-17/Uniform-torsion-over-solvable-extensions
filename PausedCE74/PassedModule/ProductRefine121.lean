import ProductRestriction120
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
namespace Cartier473
variable {S D : Scheme.{0}} [IsAffine S] {I : Type}
local notation "P" => S ⨯ projective I

set_option backward.isDefEq.respectTransparency false in
theorem productRefine121 (d : D ⟶ P) (j : I) (U W : (P).affineOpens)
    (hj : U ≤ standard_open09 S j) (h : W ≤ U) (n : ℕ) :
    let a := (standard_open09 S j).1.ι.appLE U.1
      ((standard_open09 S j).1.ι ⁻¹ᵁ U.1) le_rfl
    let b := (standard_open09 S j).1.ι.appLE W.1
      ((standard_open09 S j).1.ι ⁻¹ᵁ W.1) le_rfl
    let r := (P).presheaf.map (homOfLE (show W.1 ≤ U.1 from h)).op
    ∃! t : Γ((standard_open09 S j).1.toScheme, (standard_open09 S j).1.ι ⁻¹ᵁ U.1) ⟶
        Γ((standard_open09 S j).1.toScheme, (standard_open09 S j).1.ι ⁻¹ᵁ W.1),
      a ≫ t = r ≫ b ∧
      Ideal.map t.hom (Ideal.map a.hom ((d.ker.ideal U) ^ n)) =
        Ideal.map b.hom ((d.ker.ideal W) ^ n) := by
  intro a b r
  letI : IsIso a := productRestriction120 j U.1 hj
  let t := inv a ≫ r ≫ b
  have ht : a ≫ t = r ≫ b := by
    unfold t
    rw [IsIso.hom_inv_id_assoc]
  refine ⟨t, ⟨ht, ?_⟩, ?_⟩
  · have hm : Ideal.map r.hom (d.ker.ideal U) = d.ker.ideal W := d.ker.map_ideal h
    have eq : t.hom.comp a.hom = b.hom.comp r.hom := congrArg CommRingCat.Hom.hom ht
    have hp : Ideal.map r.hom ((d.ker.ideal U) ^ n) = (d.ker.ideal W) ^ n := by
      rw [Ideal.map_pow, hm]
    rw [Ideal.map_map, eq, ← Ideal.map_map, hp]
  · intro u hu
    apply (cancel_epi a).mp
    exact hu.1.trans ht.symm
end Cartier473
