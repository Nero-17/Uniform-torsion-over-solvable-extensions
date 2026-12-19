import Q473.Division.LombardoCM
import Q473.Division.CMSource
import Q473.Division.CMPullback
import Q473.Division.CMRationalization
import Q473.Division.IsogenyInverse
import Q473.ModelBridge.OrderConjugation

/-! The CM isogeny class of a geometric factor satisfies the geometric
endomorphism condition of Lombardo's theorem. -/

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace Q473.Division
open Q473.Variety Q473.DepthBridge Q473.ModelBridge

theorem geometricCMType_of_simpleCMIsogenyClass (uniform : GeometricUniformisation)
    {F : Type} [Field F] [NumberField F] {Y : AbelianVariety F}
    (h : SimpleCMIsogenyClass Y) : GeometricCMType Y := by
  obtain ⟨L, fieldL, alg, closure, B, i, hB, hd, rep, surj, finite⟩ := h
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  obtain ⟨E, fieldE, numE, ι, hdeg, hi, den⟩ := simpleCM_order_numberField uniform F hB
  obtain ⟨P⟩ := exists_pullback_model Y (Spec.map (CommRingCat.ofHom (algebraMap F L)))
  obtain ⟨f, hf, hker⟩ := cm_pullback P i rep surj finite
  obtain ⟨n, g, hn, hgf, hfg⟩ := quasiInverse_both_of_points f hf
  let incl : ↥(simpleOrder P.variety) →ₐ[ℤ] (ℚ ⊗[ℤ] ↥(simpleOrder P.variety)) :=
    Algebra.TensorProduct.includeRight
  obtain ⟨push⟩ := simpleOrder_conjugation f g hn hgf hfg incl.toRingHom
  obtain ⟨back⟩ := simpleOrder_conjugation g f hn hfg hgf ι
  obtain ⟨φ, hφ⟩ := cm_rationalization ι hi den push back
  exact geometricCMType_of_field P E (hdeg.trans (congrArg (2 * ·) hd)) φ hφ

theorem lombardoGround_of_CM (uniform : GeometricUniformisation) (h : LombardoCM) :
    LombardoGround := by
  intro d g hd hg
  obtain ⟨b, hb⟩ := h d g hd hg
  refine ⟨b, ?_⟩
  intro F _ _ hF Y hY hCM p _ hp
  exact hb F hF.le Y hY (geometricCMType_of_simpleCMIsogenyClass uniform hCM) p hp

end Q473.Division
