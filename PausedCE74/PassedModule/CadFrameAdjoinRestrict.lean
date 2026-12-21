import CadFrameAdjoinStable
import Mathlib.FieldTheory.Galois.Infinite

namespace Q473Plus.Cad

open AlgEquiv

variable {K L T I : Type*} [Field K] [Field L] [Algebra K L]
    (r : T → I → L) (a : (L ≃ₐ[K] L) → T → T)
    (act : ∀ (σ : L ≃ₐ[K] L) t j, σ (r t j) = r (a σ t) j)

theorem frameAdjoinRestrict_eq2970 [Normal K (frameAdjoin2970 K r)] :
    frameAdjoinRestrict2970 r a act = restrictNormalHom (frameAdjoin2970 K r) := by
  apply MonoidHom.ext
  intro σ
  apply AlgEquiv.ext
  intro z
  apply Subtype.ext
  exact (frameAdjoinRestrict_apply2970 r a act σ z).trans
    (AlgEquiv.restrictNormal_commutes σ (frameAdjoin2970 K r) z).symm

theorem frameAdjoinRestrict_surjective2970 [IsGalois K L]
    [Normal K (frameAdjoin2970 K r)] :
    Function.Surjective (frameAdjoinRestrict2970 r a act) := by
  rw [frameAdjoinRestrict_eq2970]
  exact restrictNormalHom_surjective L

end Q473Plus.Cad
