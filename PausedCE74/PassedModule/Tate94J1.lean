import Tate90H1
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

theorem comparisonIso94J1 {K L : Type} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] {A : AbelianVariety K} {W : AbelianVariety L}
    (D : PullbackModel A (residueSpecMap K L)) (f : GroundMap W D.variety)
    (data : ∀ T, ∃ (U V : Type) (δ : D.variety.sections T ≃ U)
      (β : U ≃ W.sections T) (δ' : D.variety.sections T ≃ V)
      (β' : V ≃ W.sections T) (r : U ≃ V),
      (∀ u, β' (r u) = β u) ∧ (∀ x, δ' x = r (δ x)) ∧
      (∀ y, D.eval T (f.app T y) =
        fiberSections52A1 A D.variety (canonicalArrow144 D) T (δ'.symm (β'.symm y)))) :
    (∀ T, Function.Bijective (f.app T)) ∧
    ∃ j : W.obj ≅ D.variety.obj, j.hom ≫ (canonicalArrow144 D).hom =
      (overChange A (residueSpecMap K L) W.obj).symm
        (D.eval W.obj (f.app W.obj (𝟙 W.obj))) := by
  have bij (T) : Function.Bijective (f.app T) := by
    obtain ⟨U, V, δ, β, δ', β', r, hb, hd, he⟩ := data T
    exact (comparisonGroup90H1 D f T δ β δ' β' r hb hd he).1
  letI := section_iso143 D f bij
  refine ⟨bij, (asIso ((overChange A (residueSpecMap K L) W.obj).symm
    (D.eval W.obj (f.app W.obj (𝟙 W.obj))))).trans (canonicalArrow144 D).symm, ?_⟩
  simp

end Q473Plus.Effect.RankTables
