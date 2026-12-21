import TateGeo147
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

private theorem glue148 {L : Type} [Field L] (W : AbelianVariety L)
    {S T : Over (Spec (.of L))} (u : S ⟶ T) [EffectiveEpi u]
    (z : W.sections S)
    (hz : W.restrict (pullback.fst u u) z = W.restrict (pullback.snd u u) z) :
    ∃ x, W.restrict u x = z := by
  change pullback.fst u u ≫ (show S ⟶ W.obj from z) =
    pullback.snd u u ≫ (show S ⟶ W.obj from z) at hz
  have compatible : ∀ {R} (a c : R ⟶ S), a ≫ u = c ≫ u →
      a ≫ (show S ⟶ W.obj from z) = c ≫ (show S ⟶ W.obj from z) := by
    intro R a c h
    have eq := congrArg (fun m => pullback.lift a c h ≫ m) hz
    rw [← Category.assoc, ← Category.assoc, pullback.lift_fst, pullback.lift_snd] at eq
    exact eq
  exact ⟨EffectiveEpi.desc u (show S ⟶ W.obj from z) compatible,
    EffectiveEpi.fac u (show S ⟶ W.obj from z) compatible⟩

theorem descentEffective148 {L : Type} [Field L] (W V : AbelianVariety L)
    (cover : Over (Spec (.of L)) ⥤ Over (Spec (.of L)))
    (π : cover ⟶ 𝟭 _)
    (localMap : ∀ T, W.sections (cover.obj T) ≃+ V.sections (cover.obj T))
    (nat : ∀ {S T} (u : S ⟶ T) (x : W.sections (cover.obj T)),
      localMap S (W.restrict (cover.map u) x) = V.restrict (cover.map u) (localMap T x))
    (eff : ∀ T, EffectiveEpi (π.app T))
    (cmp : ∀ T, W.sections (pullback (π.app T) (π.app T)) ≃+
      V.sections (pullback (π.app T) (π.app T)))
    (ua : ∀ T x, V.restrict (pullback.fst (π.app T) (π.app T)) (localMap T x) =
      cmp T (W.restrict (pullback.fst (π.app T) (π.app T)) x))
    (ub : ∀ T x, V.restrict (pullback.snd (π.app T) (π.app T)) (localMap T x) =
      cmp T (W.restrict (pullback.snd (π.app T) (π.app T)) x)) :
    ∃ f : GroundMap W V, (∀ T, Function.Bijective (f.app T)) ∧
      ∀ T x, V.restrict (π.app T) (f.app T x) = localMap T (W.restrict (π.app T) x) := by
  refine descentOverlap147 W V cover π localMap nat
    (fun T => pullback (π.app T) (π.app T))
    (fun T => pullback.fst (π.app T) (π.app T))
    (fun T => pullback.snd (π.app T) (π.app T))
    (fun T => pullback.condition) cmp ua ub ?_ ?_ ?_ ?_
  · intro T x y h
    letI := eff T
    exact (cancel_epi (π.app T)).mp h
  · intro T x y h
    letI := eff T
    exact (cancel_epi (π.app T)).mp h
  · intro T
    letI := eff T
    exact glue148 W (π.app T)
  · intro T
    letI := eff T
    exact glue148 V (π.app T)

end Q473Plus.Effect.RankTables
