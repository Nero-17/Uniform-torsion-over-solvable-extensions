import InversePower130
import ProductExchange126
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
namespace Cartier473
variable {S D : Scheme.{0}} [IsAffine S] {I : Type}
local notation "P" => S ⨯ projective I
set_option backward.isDefEq.respectTransparency false in
theorem productFiltered130 (d : D ⟶ P) (j k : I) (U V : (P).affineOpens)
    (hj : U ≤ standard_open09 S j) (hk : U ≤ standard_open09 S k)
    (h : V ≤ U) :
    let a := (standard_open09 S j).1.ι
    let b := (standard_open09 S k).1.ι
    let r := restrictInverse126 a (show V.1 ≤ U.1 from h)
    let s := restrictInverse126 b (show V.1 ≤ U.1 from h)
    ∃ (t : Γ((standard_open09 S j).1.toScheme, a ⁻¹ᵁ U.1) ≅
           Γ((standard_open09 S k).1.toScheme, b ⁻¹ᵁ U.1))
      (u : Γ((standard_open09 S j).1.toScheme, a ⁻¹ᵁ V.1) ≅
           Γ((standard_open09 S k).1.toScheme, b ⁻¹ᵁ V.1)),
      t.hom ≫ s = r ≫ u.hom ∧ ∀ n : ℕ,
      Ideal.map s.hom (Ideal.map t.hom.hom (inversePower130 a d U n)) =
        inversePower130 b d V n ∧
      Ideal.map u.hom.hom (Ideal.map r.hom (inversePower130 a d U n)) =
        inversePower130 b d V n := by
  intro a b r s
  obtain ⟨t,u,ht,hu,comm,_⟩ := productExchange126 d j k U V hj hk h 1
  have et : t.hom.hom.comp (a.app U.1).hom = (b.app U.1).hom :=
    congrArg CommRingCat.Hom.hom ht
  have eu : u.hom.hom.comp (a.app V.1).hom = (b.app V.1).hom :=
    congrArg CommRingCat.Hom.hom hu
  refine ⟨t,u,comm,?_⟩
  intro n
  have upper : Ideal.map t.hom.hom (inversePower130 a d U n) = inversePower130 b d U n := by
    unfold inversePower130
    rw [Ideal.map_pow, Ideal.map_map, et]
  constructor
  · rw [upper]
    exact inversePowerMap130 b d h n
  · have hr : Ideal.map r.hom (inversePower130 a d U n) = inversePower130 a d V n :=
      inversePowerMap130 a d h n
    rw [hr]
    unfold inversePower130
    rw [Ideal.map_pow, Ideal.map_map, eu]
end Cartier473
