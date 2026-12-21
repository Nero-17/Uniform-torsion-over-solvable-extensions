import Tate90H12
import Tate76E3
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix

theorem quotient_matrix94J10 {g r s : ℕ} (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) {X Y : AbelianVariety L}
    (P : BinaryProduct X Y) (W : FinitePower P.variety 4)
    (i : W.variety.obj ≅ (Over.pullback (residueSpecMap K L)).obj A.obj)
    (law : ∀ T (x y : W.variety.sections T), fiberSections52A1 A W.variety i T (x + y) =
      fiberSections52A1 A W.variety i T x + fiberSections52A1 A W.variety i T y)
    (b : ↥(division X.Points 3) →+ ↥(division Y.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure L)))
    (eX : (Fin r → ZMod 3) ≃+ ↥(division X.Points 3))
    (eY : (Fin r → ZMod 3) ≃+ ↥(division Y.Points 3))
    (l : Additive (rootsOfUnity 3 (AlgebraicClosure L)) ≃+ ZMod 3)
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (e : (Fin s → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    (w : geometricTate W.variety 3 ≃ₗ[ℤ_[3]] (FourPairs (Fin (2*g)) → ℤ_[3]))
    (σ τ : Gal L)
    : (∀ q, geo16Rep W.variety analytic σ q = geo16Rep W.variety analytic τ q) ↔
    ∀ j k : Fin s,
      geo89Incl (AlgebraicClosure L) 3 (geo72Pair P W 3 b
        (restrict76E3 W.variety σ (e (Pi.single j 1))) (e (Pi.single k 1))) =
      geo89Incl (AlgebraicClosure L) 3 (geo72Pair P W 3 b
        (restrict76E3 W.variety τ (e (Pi.single j 1))) (e (Pi.single k 1))) := by
  let U := fiberModel52A1 A W.variety i law
  let φ := (frameToTate_H12 U w e analytic).symm.trans (framePoints_H12 U w e analytic)
  have act (a : Gal L) (q : Geo16Quot W.variety) :
      (φ (geo16Rep W.variety analytic a q)).val = a • (φ q).val :=
    inverse_galois_H12 U w e analytic a q
  refine Iff.trans ?_ (matrix76E3 P W b eX eY l left e σ τ)
  constructor
  · intro h y
    obtain ⟨q, rfl⟩ := φ.surjective y
    exact (act σ q).symm.trans ((congrArg (fun z => (φ z).val) (h q)).trans (act τ q))
  · intro h q
    apply φ.injective
    apply Subtype.ext
    exact (act σ q).trans ((h (φ q)).trans (act τ q).symm)
end Q473Plus.Effect.RankTables
