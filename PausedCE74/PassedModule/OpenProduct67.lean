import Cover09
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
namespace Cartier473
noncomputable section
variable (S : Scheme.{0}) {I : Type} (j : I)
local notation "π₂" => (prod.snd : S ⨯ projective I ⟶ projective I)
local notation "U" => (coordOpen j)
local notation "V" => (π₂ ⁻¹ᵁ U)
def chartProduct67 : pullback π₂ (U).ι ≅ S ⨯ (U).toScheme where
  hom := prod.lift (pullback.fst π₂ (U).ι ≫ prod.fst) (pullback.snd π₂ (U).ι)
  inv := pullback.lift (prod.lift prod.fst (prod.snd ≫ (U).ι)) prod.snd (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · apply prod.hom_ext
      · simp
      · simp [pullback.condition]
    · simp
  inv_hom_id := by
    apply prod.hom_ext <;> simp
theorem chartSquare67 : IsPullback (V).ι (π₂ ∣_ U) π₂ (U).ι := by
  first
  | exact isPullback_morphismRestrict π₂ U
  | exact (isPullback_morphismRestrict π₂ U).flip
  | exact Scheme.Hom.isPullback_restrict π₂ U
  | exact (Scheme.Hom.isPullback_restrict π₂ U).flip
def chartOpenProduct67 : (V).toScheme ≅ S ⨯ (U).toScheme :=
  (chartSquare67 S j).isoPullback ≪≫ chartProduct67 S j
theorem chartOpenProduct67_fst : (chartOpenProduct67 S j).hom ≫ prod.fst = (V).ι ≫ prod.fst := by
  simp only [chartOpenProduct67, Iso.trans_hom, Category.assoc, chartProduct67, prod.lift_fst]
  rw [← Category.assoc, (chartSquare67 S j).isoPullback_hom_fst]
theorem chartOpenProduct67_snd : (chartOpenProduct67 S j).hom ≫ prod.snd = π₂ ∣_ U := by
  simp only [chartOpenProduct67, Iso.trans_hom, Category.assoc, chartProduct67, prod.lift_snd]
  exact (chartSquare67 S j).isoPullback_hom_snd
theorem chartOpenProduct67_affine [IsAffine S] : IsAffineOpen V := (standard_open09 S j).2
end
end Cartier473
