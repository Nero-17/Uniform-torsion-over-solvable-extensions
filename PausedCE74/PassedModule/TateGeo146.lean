import TateGeo145
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

variable {L : Type} [Field L] (W V : AbelianVariety L)
    (cover : Over (Spec (.of L)) ⥤ Over (Spec (.of L)))
    (π : cover ⟶ 𝟭 _)
    (localMap : ∀ T, W.sections (cover.obj T) ≃+ V.sections (cover.obj T))
    (nat : ∀ {S T} (u : S ⟶ T) (x : W.sections (cover.obj T)),
      localMap S (W.restrict (cover.map u) x) = V.restrict (cover.map u) (localMap T x))
    (sep : ∀ T, Function.Injective (V.restrict (π.app T)))
    (lift : ∀ T (x : W.sections T), ∃ y : V.sections T,
      V.restrict (π.app T) y = localMap T (W.restrict (π.app T) x))

private theorem restrict_square146 (T S) (u : S ⟶ T) (x : W.sections T) :
    W.restrict (π.app S) (W.restrict u x) =
      W.restrict (cover.map u) (W.restrict (π.app T) x) := by
  change π.app S ≫ u ≫ (show T ⟶ W.obj from x) =
    cover.map u ≫ π.app T ≫ (show T ⟶ W.obj from x)
  rw [← Category.assoc, ← Category.assoc, π.naturality] <;> rfl

noncomputable def descentMap146 : GroundMap W V where
  app T :=
    { toFun := fun x => Classical.choose (lift T x)
      map_zero' := by
        apply sep T
        rw [Classical.choose_spec (lift T 0), map_zero, map_zero, map_zero]
      map_add' := by
        intro x y
        apply sep T
        rw [Classical.choose_spec (lift T (x+y)), map_add, map_add,
          map_add, Classical.choose_spec (lift T x), Classical.choose_spec (lift T y)] }
  natural := by
    intro S T u x
    apply sep S
    change V.restrict (π.app S) (Classical.choose (lift S (W.restrict u x))) =
      V.restrict (π.app S) (V.restrict u (Classical.choose (lift T x)))
    rw [Classical.choose_spec (lift S (W.restrict u x)), restrict_square146,
      restrict_square146, Classical.choose_spec (lift T x), nat]

theorem descentBijective146
    (sepW : ∀ T, Function.Injective (W.restrict (π.app T)))
    (back : ∀ T (y : V.sections T), ∃ x : W.sections T,
      W.restrict (π.app T) x = (localMap T).symm (V.restrict (π.app T) y))
    (T) : Function.Bijective ((descentMap146 W V cover π localMap nat sep lift).app T) := by
  have ev (x : W.sections T) :
      V.restrict (π.app T) ((descentMap146 W V cover π localMap nat sep lift).app T x) =
      localMap T (W.restrict (π.app T) x) := Classical.choose_spec (lift T x)
  constructor
  · intro x y h
    apply sepW T
    apply (localMap T).injective
    rw [← ev, ← ev, h]
  · intro y
    obtain ⟨x, hx⟩ := back T y
    refine ⟨x, sep T ?_⟩
    rw [ev, hx, AddEquiv.apply_symm_apply]

end Q473Plus.Effect.RankTables
