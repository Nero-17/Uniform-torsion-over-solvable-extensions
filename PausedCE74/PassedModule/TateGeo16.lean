import TateGeo14

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (h : GeometricUniformisation)

abbrev Geo16Quot :=
  tower ℤ_[3] 3 ↥(primary 3 A.Points) ⧸
    (levelProjection (M := ↥(primary 3 A.Points)) ℤ_[3] 3 1).ker

theorem geo16_exists (σ : Field.absoluteGaloisGroup K) (q : Geo16Quot A) :
    ∃ z : Geo16Quot A, (geometricQuot473 A 3 1 h z).val =
      σ • (geometricQuot473 A 3 1 h q).val := by
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨QuotientAddGroup.mk (primaryThreeIntRep A σ x),
    geometricThreeReduction_galois A h σ x⟩

noncomputable def geo16Map (σ : Field.absoluteGaloisGroup K) (q : Geo16Quot A) :=
  Classical.choose (geo16_exists A h σ q)

theorem geo16_intertwine (σ : Field.absoluteGaloisGroup K) (q : Geo16Quot A) :
    (geometricQuot473 A 3 1 h (geo16Map A h σ q)).val =
      σ • (geometricQuot473 A 3 1 h q).val :=
  Classical.choose_spec (geo16_exists A h σ q)

theorem geo16_mk (σ : Field.absoluteGaloisGroup K) (x : geometricTate A 3) :
    geo16Map A h σ (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (primaryThreeIntRep A σ x) := by
  apply (geometricQuot473 A 3 1 h).injective
  apply Subtype.ext
  exact (geo16_intertwine A h σ _).trans (geometricThreeReduction_galois A h σ x).symm

noncomputable instance quotientComposition16 : Group (AddAut (Geo16Quot A)) where
  one := AddEquiv.refl _
  mul g h := h.trans g
  inv g := g.symm
  mul_assoc g h k := by apply AddEquiv.ext; intro x; rfl
  one_mul g := by apply AddEquiv.ext; intro x; rfl
  mul_one g := by apply AddEquiv.ext; intro x; rfl
  inv_mul_cancel g := by
    apply AddEquiv.ext
    intro x
    exact g.symm_apply_apply x

noncomputable def geo16Rep : Field.absoluteGaloisGroup K →* AddAut (Geo16Quot A) where
  toFun σ :=
    { toFun := geo16Map A h σ
      invFun := geo16Map A h σ⁻¹
      left_inv := by
        intro q
        apply (geometricQuot473 A 3 1 h).injective
        apply Subtype.ext
        rw [geo16_intertwine, geo16_intertwine, inv_smul_smul]
      right_inv := by
        intro q
        apply (geometricQuot473 A 3 1 h).injective
        apply Subtype.ext
        rw [geo16_intertwine, geo16_intertwine, smul_inv_smul]
      map_add' := by
        intro q z
        refine Quotient.inductionOn₂ q z ?_
        intro x y
        change geo16Map A h σ (QuotientAddGroup.mk (x + y)) = _
        rw [geo16_mk, map_add, geo16_mk, geo16_mk]
        rfl }
  map_one' := by
    apply AddEquiv.ext
    intro q
    change geo16Map A h 1 q = q
    apply (geometricQuot473 A 3 1 h).injective
    apply Subtype.ext
    rw [geo16_intertwine, one_smul]
  map_mul' σ τ := by
    apply AddEquiv.ext
    intro q
    change geo16Map A h (σ * τ) q = geo16Map A h σ (geo16Map A h τ q)
    apply (geometricQuot473 A 3 1 h).injective
    apply Subtype.ext
    rw [geo16_intertwine, geo16_intertwine, geo16_intertwine, mul_smul]

theorem geo16Rep_apply (σ : Field.absoluteGaloisGroup K) (q : Geo16Quot A) :
    (geometricQuot473 A 3 1 h (geo16Rep A h σ q)).val =
      σ • (geometricQuot473 A 3 1 h q).val :=
  geo16_intertwine A h σ q

end Q473Plus.Effect.RankTables

