import TateGeo144
import Tate80F1
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

theorem comparisonGroup90H1 {K L : Type} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] {A : AbelianVariety K} {W : AbelianVariety L}
    (D : PullbackModel A (residueSpecMap K L)) (f : GroundMap W D.variety)
    (T) {U V : Type*} (δ : D.variety.sections T ≃ U) (β : U ≃ W.sections T)
    (δ' : D.variety.sections T ≃ V) (β' : V ≃ W.sections T) (r : U ≃ V)
    (hb : ∀ u, β' (r u) = β u) (hd : ∀ x, δ' x = r (δ x))
    (localEq : ∀ y, D.eval T (f.app T y) =
      fiberSections52A1 A D.variety (canonicalArrow144 D) T (δ'.symm (β'.symm y))) :
    Function.Bijective (f.app T) ∧
    (∀ x y, β (δ (x + y)) = β (δ x) + β (δ y)) ∧
    (∀ x y, δ.symm (β.symm (x + y)) = δ.symm (β.symm x) + δ.symm (β.symm y)) := by
  have eq (y : W.sections T) : f.app T y = δ.symm (β.symm y) := by
    apply (D.eval T).injective
    rw [localEq, canonicalEval144, (comparisonProjections80F1 δ β δ' β' r hb hd).2]
  have bij : Function.Bijective (f.app T) := by
    change Function.Bijective (fun y => f.app T y)
    rw [funext eq]
    exact δ.symm.bijective.comp β.symm.bijective
  have cancel (x : D.variety.sections T) : f.app T (β (δ x)) = x := by
    rw [eq, β.symm_apply_apply, δ.symm_apply_apply]
  refine ⟨bij, ?_, ?_⟩
  · intro x y
    apply bij.injective
    rw [cancel, map_add, cancel, cancel]
  · intro x y
    rw [← eq, ← eq, ← eq, map_add]
end Q473Plus.Effect.RankTables
