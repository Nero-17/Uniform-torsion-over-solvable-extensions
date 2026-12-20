import ITatePadic
import ITateModule
import Stab

namespace Q473.ITateProd
open Q473.Variety
variable {K : Type} [Field K] (A : AbelianVariety K) (p : ℕ) [Fact p.Prime]

noncomputable def geometricPointAction (σ : Field.absoluteGaloisGroup K) :
    A.Points ≃+ A.Points where
  toFun x := σ • x
  invFun x := σ⁻¹ • x
  left_inv x := inv_smul_smul σ x
  right_inv x := smul_inv_smul σ x
  map_add' x y := smul_add σ x y

noncomputable abbrev geometricTate := tower ℤ_[p] p (primary p A.Points)

noncomputable def primaryGaloisRep :
    Field.absoluteGaloisGroup K →* (geometricTate A p ≃ₗ[ℤ_[p]] geometricTate A p) :=
  padicRep (primaryAction p (geometricPointAction A))
    (primaryOne p _ (fun x => one_smul (Field.absoluteGaloisGroup K) x))
    (primaryMul p _ (fun σ τ x => mul_smul σ τ x))

theorem primaryGaloisRep_apply (σ : Field.absoluteGaloisGroup K)
    (x : geometricTate A p) (n : ℕ) :
    ((primaryGaloisRep A p σ x).val n).val = σ • (x.val n).val := rfl

end Q473.ITateProd

