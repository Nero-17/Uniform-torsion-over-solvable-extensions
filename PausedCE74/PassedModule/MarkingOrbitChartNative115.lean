import MarkingPointDescentNative112
import MarkingPointOrbitNative112
open Q473Plus.Lie.Grid.Model
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

theorem marking_orbit_chart115 {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {A : AbelianVariety K} (W : AbelianVariety L)
    (D : PullbackModel A (residueSpecMap K L))
    (cover : Over (Spec (.of L)) ⥤ Over (Spec (.of L)))
    (π : cover ⟶ 𝟭 _)
    (U : Over (Spec (.of L))) (mark : ∀ T, cover.obj T ⟶ U)
    (chart : ∀ T, (T ⟶ U) → W.sections T ≃+ D.variety.sections T)
    (I : Over (Spec (.of L)) → Type*) (C : Type*)
    {V B : Type} [AddCommGroup V] [AddCommGroup B]
    [Module (ZMod 3) V] [Module (ZMod 3) B] [Fintype (V ≃ₗ[ZMod 3] B)]
    (sectionMap : (V ≃ₗ[ZMod 3] B) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) (AlgebraicClosure K)))
    (shift : ∀ r u, sectionMap (markingRight90 r u) = shiftFree91 (sectionMap r) u)
    (frame : ∀ T, (T ⟶ U) → I T → MarkingPair104 V B (AlgebraicClosure K))
    (z : momentIndex94 (V ≃ₗ[ZMod 3] B) (V ≃ₗ[ZMod 3] V) → K)
    (fiber : ∀ T a i, finiteMoments94 sectionMap (frame T a i).1 (frame T a i).2 =
      fun j => algebraMap K (AlgebraicClosure K) (z j))
    (src : ∀ T, (T ⟶ U) → I T → W.sections T → C)
    (tgt : ∀ T, (T ⟶ U) → I T → D.variety.sections T → C)
    (detect : ∀ T a, Function.Injective (fun y => fun i => tgt T a i y))
    (matchChart : ∀ T a i x, tgt T a i (chart T a x) = src T a i x)
    (act : (V ≃ₗ[ZMod 3] V) → C → C)
    (covary : ∀ T (a b : T ⟶ U) (i : I T) u,
      diagonal104 (frame T a i) u = frame T b i →
      (∀ x, src T b i x = act u (src T a i x)) ∧
      (∀ y, tgt T b i y = act u (tgt T a i y)))
    (testMap : ∀ {S T : Over (Spec (.of L))}, (S ⟶ T) → I S → I T)
    (pull : ∀ {S T : Over (Spec (.of L))}, (S ⟶ T) → I S → C → C)
    (srcRes : ∀ {S T} (u : S ⟶ T) (a : T ⟶ U) (i : I S) (x : W.sections T),
      src S (u ≫ a) i (W.restrict u x) = pull u i (src T a (testMap u i) x))
    (tgtRes : ∀ {S T} (u : S ⟶ T) (a : T ⟶ U) (i : I S) (y : D.variety.sections T),
      tgt S (u ≫ a) i (D.variety.restrict u y) = pull u i (tgt T a (testMap u i) y))
    (eff : ∀ T, EffectiveEpi (π.app T)) :
    ∃ (f : GroundMap W D.variety) (bij : ∀ T, Function.Bijective (f.app T)),
      (∀ T x, fiberSections52A1 A W (canonicalArrow144 (comparisonModel145 D f bij)) T x =
        D.eval T (f.app T x)) ∧
      ∀ g : GroundMap W D.variety, (∀ T x, D.variety.restrict (π.app T) (g.app T x) =
        chart (cover.obj T) (mark T) (W.restrict (π.app T) x)) ↔ ∀ T x, g.app T x = f.app T x := by
  refine marking_point_descent112 W D cover π U mark chart I C (V ≃ₗ[ZMod 3] V)
    src tgt detect matchChart act ?_ testMap pull srcRes tgtRes eff
  intro T a b i
  obtain ⟨u,hu,_⟩ := (marking_point_orbit112 sectionMap shift (frame T a) (frame T b)).mp
    (fun j => (fiber T a j).trans (fiber T b j).symm)
  exact ⟨u i,covary T a b i (u i) (hu i)⟩

#print axioms marking_orbit_chart115
end Q473Plus.Effect.RankTables
