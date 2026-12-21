import Tate94J11
import TateGeo139
import TateGeo143
import Tate80F11
import TateGeo142
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix

theorem fiber_frame_imageK11 {g p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g)
    {X Y : AbelianVariety L} (P : BinaryProduct X Y) (W : FinitePower P.variety 4)
    (i : W.variety.obj ≅ (Over.pullback (residueSpecMap K L)).obj A.obj)
    (law : ∀ T (x y : W.variety.sections T), fiberSections52A1 A W.variety i T (x + y) =
      fiberSections52A1 A W.variety i T x + fiberSections52A1 A W.variety i T y)
    (b : ↥(division X.Points 3) →+ ↥(division Y.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure L)))
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (right : ∀ d, (∀ a, b a d = 0) → d = 0)
    {r : ℕ} (e : (Fin r → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    :
    ∃ w : geometricTate W.variety p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
      (∀ s : Gal L, ∀ y, w (primaryGaloisRep W.variety p s y) =
        (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ w y) ∧
      (∀ s : Gal L, ∀ x, w.symm ((zarhinAction analytic p A dim
        (residueRestriction K L s)).val *ᵥ x) =
          primaryGaloisRep W.variety p s (w.symm x)) ∧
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
  let U := fiberModel52A1 A W.variety i law
  obtain ⟨w, hw, mem, fixed⟩ := fiber_frame_imageJ11 (p := p)
    analytic A dim P W U U rfl b left right e
  refine ⟨w, hw, ?_, mem, fixed⟩
  intro s x
  apply w.injective
  rw [LinearEquiv.apply_symm_apply, hw, LinearEquiv.apply_symm_apply]

end Q473Plus.Effect.RankTables
