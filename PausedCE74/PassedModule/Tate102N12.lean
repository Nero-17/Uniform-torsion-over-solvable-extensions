import Tate98L12
import TateGeo143

open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {A : AbelianVariety K} {V : AbelianVariety L}
    (D : PullbackModel A (residueSpecMap K L)) (f : GroundMap V D.variety)
    (bij : ∀ T, Function.Bijective (f.app T))

noncomputable def comparisonModel_N12 (hbij : ∀ T, Function.Bijective (f.app T)) :
    PullbackModel A (residueSpecMap K L) := by
  letI := section_iso143 D f hbij
  let i := asIso ((overChange A (residueSpecMap K L) V.obj).symm
    (D.eval V.obj (f.app V.obj (𝟙 V.obj))))
  have h : D.eval V.obj (f.app V.obj (𝟙 V.obj)) =
      overChange A (residueSpecMap K L) V.obj i.hom :=
    ((overChange A (residueSpecMap K L) V.obj).apply_symm_apply _).symm
  have ev (T) (x : V.sections T) :
      fiberSections52A1 A V i T x = D.eval T (f.app T x) := by
    have hh := f.natural (show T ⟶ V.obj from x) (𝟙 V.obj)
    have hx : V.restrict (show T ⟶ V.obj from x) (𝟙 V.obj) = x :=
      Category.comp_id (show T ⟶ V.obj from x)
    rw [hx] at hh
    rw [hh, D.natural, h]
    exact overChange_natural A (residueSpecMap K L) (show T ⟶ V.obj from x) i.hom
  have law (T) (x y : V.sections T) :
      fiberSections52A1 A V i T (x + y) =
        fiberSections52A1 A V i T x + fiberSections52A1 A V i T y := by
    rw [ev, ev, ev, map_add, map_add]
  exact fiberModel52A1 A V i law

theorem comparison_eval_N12 (T) (x : V.sections T) :
    (comparisonModel_N12 D f bij).eval T x = D.eval T (f.app T x) := by
  have hh := f.natural (show T ⟶ V.obj from x) (𝟙 V.obj)
  have hx : V.restrict (show T ⟶ V.obj from x) (𝟙 V.obj) = x := Category.comp_id (show T ⟶ V.obj from x)
  rw [hx] at hh
  rw [hh, D.natural]
  letI := section_iso143 D f bij
  let u := (overChange A (residueSpecMap K L) V.obj).symm
    (D.eval V.obj (f.app V.obj (𝟙 V.obj)))
  change overChange A (residueSpecMap K L) T ((show T ⟶ V.obj from x) ≫ u) = _
  rw [overChange_natural]
  exact congrArg (A.restrict ((Over.map (residueSpecMap K L)).map
    (show T ⟶ V.obj from x))) ((overChange A (residueSpecMap K L) V.obj).apply_symm_apply _)

theorem comparison_inverse_N12 {r : ℕ}
    (e : (Fin r → ZMod 3) ≃+ ↥(division V.Points 3))
    (a : GeometricUniformisation) (s : Gal L) (v : Fin r → ZMod 3) :
    let U := comparisonModel_N12 D f bij
    letI := quotientModule_J12 U e a
    residuePointEquiv U (geometricQuot473 V 3 1 a
      (geo16Rep V a s ((quotientLinear_J12 U e a).symm v))).val =
      (show Gal K from residueRestriction K L s) • (residueLevel138 U 3 (e v)).val :=
  inverse_restrict_L12 (comparisonModel_N12 D f bij) e a s v

end Q473Plus.Effect.RankTables

