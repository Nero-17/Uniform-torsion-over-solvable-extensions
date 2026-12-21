import TateGeo139
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix

theorem fiber_frame_image141 {g p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g)
    {X Y : AbelianVariety L} (P : BinaryProduct X Y) (W : FinitePower P.variety 4)
    (i : W.variety.obj ≅ (Over.pullback (residueSpecMap K L)).obj A.obj)
    (D : PullbackModel A (residueSpecMap K L)) (f : GroundMap W.variety D.variety)
    (h : D.eval W.variety.obj (f.app W.variety.obj (𝟙 W.variety.obj)) =
      overChange A (residueSpecMap K L) W.variety.obj i.hom)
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
  have ev (T) (x : W.variety.sections T) :
      fiberSections52A1 A W.variety i T x = D.eval T (f.app T x) := by
    have hh := f.natural (show T ⟶ W.variety.obj from x) (𝟙 W.variety.obj)
    have hx : W.variety.restrict (show T ⟶ W.variety.obj from x) (𝟙 W.variety.obj) = x :=
      Category.comp_id (show T ⟶ W.variety.obj from x)
    rw [hx] at hh
    rw [hh, D.natural, h]
    exact overChange_natural A (residueSpecMap K L) (show T ⟶ W.variety.obj from x) i.hom
  have law (T) (x y : W.variety.sections T) :
      fiberSections52A1 A W.variety i T (x + y) =
        fiberSections52A1 A W.variety i T x + fiberSections52A1 A W.variety i T y := by
    rw [ev, ev, ev, map_add, map_add]
  exact fiber_frame_image139 analytic A dim P W i law b left right e

end Q473Plus.Effect.RankTables

