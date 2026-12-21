import TateGeo142
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix

theorem section_iso143 {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {A : AbelianVariety K} {V : AbelianVariety L}
    (D : PullbackModel A (residueSpecMap K L)) (f : GroundMap V D.variety)
    (bij : ∀ T, Function.Bijective (f.app T)) :
    IsIso ((overChange A (residueSpecMap K L) V.obj).symm
      (D.eval V.obj (f.app V.obj (𝟙 V.obj)))) := by
  let Y := (Over.pullback (residueSpecMap K L)).obj A.obj
  let a : V.obj ⟶ Y := (overChange A (residueSpecMap K L) V.obj).symm
    (D.eval V.obj (f.app V.obj (𝟙 V.obj)))
  have ev (T) (x : T ⟶ V.obj) :
      overChange A (residueSpecMap K L) T (x ≫ a) = D.eval T (f.app T x) := by
    have hx : V.restrict x (𝟙 V.obj) = x := Category.comp_id x
    have hh := f.natural x (𝟙 V.obj)
    rw [hx] at hh
    rw [hh, D.natural, overChange_natural]
    exact congrArg (A.restrict ((Over.map (residueSpecMap K L)).map x))
      ((overChange A (residueSpecMap K L) V.obj).apply_symm_apply _)
  obtain ⟨g, hg⟩ := (bij Y).surjective
    ((D.eval Y).symm (overChange A (residueSpecMap K L) Y (𝟙 Y)))
  let inv : Y ⟶ V.obj := g
  have hr : inv ≫ a = 𝟙 Y := by
    apply (overChange A (residueSpecMap K L) Y).injective
    rw [ev]
    exact (congrArg (D.eval Y) hg).trans ((D.eval Y).apply_symm_apply _)
  have hl : a ≫ inv = 𝟙 V.obj := by
    apply (bij V.obj).injective
    apply (D.eval V.obj).injective
    rw [← ev V.obj (a ≫ inv), ← ev V.obj (𝟙 V.obj), Category.assoc, hr,
      Category.comp_id, Category.id_comp]
  exact ⟨⟨inv, hl, hr⟩⟩

theorem fiber_frame_image143 {g p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g)
    {X Y : AbelianVariety L} (P : BinaryProduct X Y) (W : FinitePower P.variety 4)
    (D : PullbackModel A (residueSpecMap K L)) (f : GroundMap W.variety D.variety)
    (bij : ∀ T, Function.Bijective (f.app T))
    (b : ↥(division X.Points 3) →+ ↥(division Y.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure L)))
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (right : ∀ d, (∀ a, b a d = 0) → d = 0)
    {r : ℕ} (e : (Fin r → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    :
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
  letI := section_iso143 D f bij
  exact fiber_frame_image142 analytic A dim P W D f b left right e

end Q473Plus.Effect.RankTables
