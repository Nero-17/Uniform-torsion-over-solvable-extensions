import TateGeo145
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (D : PullbackModel A (residueSpecMap K L)) (V : AbelianVariety L)

theorem glueComparisonP11 (q : ∀ T, V.sections T ≃ D.variety.sections T)
    (cover : ∀ S, ∃ (R : _) (u : R ⟶ S)
        (d : D.variety.sections S →+ D.variety.sections R)
        (c : V.sections S →+ D.variety.sections R),
      Function.Injective (D.variety.restrict u) ∧
      (∀ y, D.variety.restrict u y = d y) ∧
      (∀ x, d (q S x) = c x) ∧
      (∀ T (v : S ⟶ T) (x : V.sections T),
        d (D.variety.restrict v (q T x)) = c (V.restrict v x))) :
    ∃ (f : GroundMap V D.variety) (bij : ∀ T, Function.Bijective (f.app T))
        (inv : GroundMap D.variety V),
      (∀ T x, f.app T x = q T x) ∧
      (∀ T x, inv.app T (f.app T x) = x) ∧
      (∀ T y, f.app T (inv.app T y) = y) ∧
      (∀ T x, fiberSections52A1 A V (canonicalArrow144 (comparisonModel145 D f bij)) T x =
        D.eval T (q T x)) ∧
      (∀ T x, (compareModel136 D (comparisonModel145 D f bij)).app T x = q T x) := by
  have law : ∀ T (x y : V.sections T), q T (x + y) = q T x + q T y := by
    intro T x y
    obtain ⟨R,u,d,c,sep,hd,h,_⟩ := cover T
    apply sep
    rw [hd, hd, h, map_add, map_add, h, h]
  have natq : ∀ S T (v : S ⟶ T) (x : V.sections T),
      q S (V.restrict v x) = D.variety.restrict v (q T x) := by
    intro S T v x
    obtain ⟨R,u,d,c,sep,hd,h,k⟩ := cover S
    apply sep
    rw [hd, hd, h, k T v x]
  let z : ∀ T, V.sections T ≃+ D.variety.sections T :=
    fun T => { toEquiv := q T, map_add' := law T }
  let f : GroundMap V D.variety := {
    app := fun T => (z T).toAddMonoidHom
    natural := by
      intro S T v x
      exact natq S T v x }
  have bij : ∀ T, Function.Bijective (f.app T) := fun T => (q T).bijective
  let inv : GroundMap D.variety V := {
    app := fun T => (z T).symm.toAddMonoidHom
    natural := by
      intro S T v y
      apply (q S).injective
      change q S ((q S).symm (D.variety.restrict v y)) =
        q S (V.restrict v ((q T).symm y))
      rw [Equiv.apply_symm_apply, natq S T v, Equiv.apply_symm_apply] }
  exact ⟨f, bij, inv, fun _ _ => rfl, fun T => (z T).symm_apply_apply,
    fun T => (z T).apply_symm_apply, comparisonEval145 D f bij, comparisonUnique145 D f bij⟩

end Q473Plus.Effect.RankTables
