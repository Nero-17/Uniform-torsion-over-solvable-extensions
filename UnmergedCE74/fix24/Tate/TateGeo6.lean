import TateGeo4
import TateGeo5

namespace Q473Plus.Cad.Fiber7
open Q473.ITateProd Q473.Variety

variable {K : Type} [Field K] (A : AbelianVariety K)

noncomputable def geometricThreeAdd (σ : Field.absoluteGaloisGroup K) :
    ↥(threePoints ↥(primary 3 A.Points)) ≃+ ↥(threePoints ↥(primary 3 A.Points)) := by
  let u := primaryAction 3 (geometricPointAction A) σ
  exact {
    toFun := fun x => ⟨u x.val, by
      change (3 : ℕ) • u x.val = 0
      rw [← map_nsmul, show (3 : ℕ) • x.val = 0 from x.property, map_zero]⟩
    invFun := fun x => ⟨u.symm x.val, by
      change (3 : ℕ) • u.symm x.val = 0
      rw [← map_nsmul, show (3 : ℕ) • x.val = 0 from x.property, map_zero]⟩
    left_inv := fun x => Subtype.ext (u.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (u.apply_symm_apply x.val)
    map_add' := fun x y => Subtype.ext (map_add u x.val y.val) }

noncomputable def geometricThreeRep :
    letI := threeModule ↥(primary 3 A.Points)
    Field.absoluteGaloisGroup K →*
      (↥(threePoints ↥(primary 3 A.Points)) ≃ₗ[ZMod 3] ↥(threePoints ↥(primary 3 A.Points))) := by
  letI := threeModule ↥(primary 3 A.Points)
  refine {
    toFun := fun σ => { geometricThreeAdd A σ with
      map_smul' := by
        intro a x
        exact map_nsmul (geometricThreeAdd A σ) a.val x }
    map_one' := ?_
    map_mul' := ?_ }
  · apply LinearEquiv.ext
    intro x
    exact Subtype.ext (Subtype.ext (one_smul (Field.absoluteGaloisGroup K) x.val.val))
  · intro σ τ
    apply LinearEquiv.ext
    intro x
    exact Subtype.ext (Subtype.ext (mul_smul σ τ x.val.val))

theorem geometricThreeRep_first (σ : Field.absoluteGaloisGroup K)
    (x : geometricTate A 3) :
    letI := threeModule ↥(primary 3 A.Points)
    (primaryThreeIntRep A σ x).val 1 =
      (geometricThreeRep A σ (reduceTowerThree ℤ_[3] ↥(primary 3 A.Points) x)).val := by
  exact Subtype.ext (primaryThreeIntRep_first A σ x)

end Q473Plus.Cad.Fiber7

