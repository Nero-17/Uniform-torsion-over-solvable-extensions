import TateGeo146
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

theorem descentOverlap147 {L : Type} [Field L] (W V : AbelianVariety L)
    (cover : Over (Spec (.of L)) ⥤ Over (Spec (.of L)))
    (π : cover ⟶ 𝟭 _)
    (localMap : ∀ T, W.sections (cover.obj T) ≃+ V.sections (cover.obj T))
    (nat : ∀ {S T} (u : S ⟶ T) (x : W.sections (cover.obj T)),
      localMap S (W.restrict (cover.map u) x) = V.restrict (cover.map u) (localMap T x))
    (R : Over (Spec (.of L)) → Over (Spec (.of L)))
    (a b : ∀ T, R T ⟶ cover.obj T)
    (ha : ∀ T, a T ≫ π.app T = b T ≫ π.app T)
    (cmp : ∀ T, W.sections (R T) ≃+ V.sections (R T))
    (ua : ∀ T x, V.restrict (a T) (localMap T x) = cmp T (W.restrict (a T) x))
    (ub : ∀ T x, V.restrict (b T) (localMap T x) = cmp T (W.restrict (b T) x))
    (sepW : ∀ T, Function.Injective (W.restrict (π.app T)))
    (sepV : ∀ T, Function.Injective (V.restrict (π.app T)))
    (glueW : ∀ T (z : W.sections (cover.obj T)),
      W.restrict (a T) z = W.restrict (b T) z → ∃ x, W.restrict (π.app T) x = z)
    (glueV : ∀ T (z : V.sections (cover.obj T)),
      V.restrict (a T) z = V.restrict (b T) z → ∃ y, V.restrict (π.app T) y = z) :
    ∃ f : GroundMap W V, (∀ T, Function.Bijective (f.app T)) ∧
      ∀ T x, V.restrict (π.app T) (f.app T x) = localMap T (W.restrict (π.app T) x) := by
  have lift (T) (x : W.sections T) : ∃ y : V.sections T,
      V.restrict (π.app T) y = localMap T (W.restrict (π.app T) x) := by
    apply glueV T
    rw [ua, ub]
    apply congrArg (fun z => cmp T z)
    change a T ≫ π.app T ≫ (show T ⟶ W.obj from x) =
      b T ≫ π.app T ≫ (show T ⟶ W.obj from x)
    rw [← Category.assoc, ← Category.assoc, ha]
  have back (T) (y : V.sections T) : ∃ x : W.sections T,
      W.restrict (π.app T) x = (localMap T).symm (V.restrict (π.app T) y) := by
    apply glueW T
    apply (cmp T).injective
    rw [← ua, ← ub, AddEquiv.apply_symm_apply]
    change a T ≫ π.app T ≫ (show T ⟶ V.obj from y) =
      b T ≫ π.app T ≫ (show T ⟶ V.obj from y)
    rw [← Category.assoc, ← Category.assoc, ha]
  exact ⟨descentMap146 W V cover π localMap nat sepV lift,
    descentBijective146 W V cover π localMap nat sepV lift sepW back,
    fun T x => Classical.choose_spec (lift T x)⟩

end Q473Plus.Effect.RankTables
