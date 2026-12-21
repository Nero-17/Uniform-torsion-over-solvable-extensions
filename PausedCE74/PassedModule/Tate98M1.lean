import Tate98L1
open CategoryTheory CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix

theorem fiber_frame_image98M1 {g p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g)
    {X Y : AbelianVariety L} (P : BinaryProduct X Y) (W : FinitePower P.variety 4)
    (D : PullbackModel A (residueSpecMap K L)) (f : GroundMap W.variety D.variety)
    (cover : ∀ T, ∃ (S : _) (u : S ⟶ T) (U : Type)
        (δ : D.variety.sections S ≃ U) (β : U ≃ W.variety.sections S),
      EffectiveEpi u ∧
      (∀ x, W.variety.restrict (pullback.fst u u) (β (δ (D.variety.restrict u x))) =
        W.variety.restrict (pullback.snd u u) (β (δ (D.variety.restrict u x)))) ∧
      (∀ y, β (δ (D.variety.restrict u (f.app T y))) = W.variety.restrict u y))
    (b : ↥(division X.Points 3) →+ ↥(division Y.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure L)))
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (right : ∀ d, (∀ a, b a d = 0) → d = 0)
    {r : ℕ} (e : (Fin r → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    :
    ∃ j : W.variety.obj ≅ D.variety.obj,
      (j.hom ≫ (canonicalArrow144 D).hom =
        (overChange A (residueSpecMap K L) W.variety.obj).symm
          (D.eval W.variety.obj (f.app W.variety.obj (𝟙 W.variety.obj)))) ∧
      (j.inv ≫ (overChange A (residueSpecMap K L) W.variety.obj).symm
          (D.eval W.variety.obj (f.app W.variety.obj (𝟙 W.variety.obj))) =
        (canonicalArrow144 D).hom) ∧
    ∃ w : geometricTate W.variety p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
      (∀ s : Gal L, ∀ y, w (primaryGaloisRep W.variety p s y) =
        (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ w y) ∧
      (∀ s : Gal L, zarhinAction analytic p A dim (residueRestriction K L s) ∈
        (zarhinAction analytic p A dim).range) ∧
      ∀ s : Gal L, ((∀ x : division A.Points 3,
      (show Gal K from residueRestriction K L s) • x.val =
        x.val) ↔
      ∀ i j : Fin r, ∀ y : division W.variety.Points 3,
        y.val = s • (e (Pi.single i 1)).val →
        geo89Incl (AlgebraicClosure L) 3 (geo72Pair P W 3 b y (e (Pi.single j 1))) =
        geo89Incl (AlgebraicClosure L) 3
          (geo72Pair P W 3 b (e (Pi.single i 1)) (e (Pi.single j 1)))) := by
  refine fiber_frame_image98L1 (p := p) analytic A dim P W D f ?_ b left right e
  intro T
  obtain ⟨S, u, U, δ, β, hu, overlap, localEq⟩ := cover T
  letI : EffectiveEpi u := hu
  refine ⟨S, pullback u u, u, pullback.fst u u, pullback.snd u u, U, δ, β,
    ?_, ?_, ?_, overlap, localEq⟩
  · intro x y h
    exact (cancel_epi u).mp h
  · intro x y h
    exact (cancel_epi u).mp h
  · intro z hz
    change pullback.fst u u ≫ (show S ⟶ W.variety.obj from z) =
      pullback.snd u u ≫ (show S ⟶ W.variety.obj from z) at hz
    have compatible : ∀ {R} (a c : R ⟶ S), a ≫ u = c ≫ u →
        a ≫ (show S ⟶ W.variety.obj from z) = c ≫ (show S ⟶ W.variety.obj from z) := by
      intro R a c h
      have eq := congrArg (fun m => pullback.lift a c h ≫ m) hz
      rw [← Category.assoc, ← Category.assoc, pullback.lift_fst, pullback.lift_snd] at eq
      exact eq
    exact ⟨EffectiveEpi.desc u (show S ⟶ W.variety.obj from z) compatible,
      EffectiveEpi.fac u (show S ⟶ W.variety.obj from z) compatible⟩

end Q473Plus.Effect.RankTables
