import Tate94J12
import Tate94J10
import Tate90H10
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix

theorem linear_matrix98L10 {g r s : ℕ} (analytic : GeometricUniformisation)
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
    :
    (let U := fiberModel52A1 A W.variety i law
     letI := quotientModule_J12 U e analytic
     ∀ q : Geo16Quot W.variety,
       quotientLinear_J12 U e analytic (geo16Rep W.variety analytic σ q) =
       quotientLinear_J12 U e analytic (geo16Rep W.variety analytic τ q)) ↔
    ∀ j k : Fin s,
      geo89Incl (AlgebraicClosure L) 3 (geo72Pair P W 3 b
        (restrict76E3 W.variety σ (e (Pi.single j 1))) (e (Pi.single k 1))) =
      geo89Incl (AlgebraicClosure L) 3 (geo72Pair P W 3 b
        (restrict76E3 W.variety τ (e (Pi.single j 1))) (e (Pi.single k 1))) := by
  let U := fiberModel52A1 A W.variety i law
  letI := quotientModule_J12 U e analytic
  refine Iff.trans ?_ (quotient_matrix94J10 analytic A P W i law b eX eY l left e w σ τ)
  constructor
  · intro h q
    exact (quotientLinear_J12 U e analytic).injective (h q)
  · intro h
    exact fun q => congrArg (quotientLinear_J12 U e analytic) (h q)

theorem integral_linear98L10 {g r s : ℕ} (analytic : GeometricUniformisation)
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
    (M N : Matrix (FourPairs (Fin (2*g))) (FourPairs (Fin (2*g))) ℤ_[3])
    (hm : ∀ y, w (primaryGaloisRep W.variety 3 σ y) = M *ᵥ w y)
    (hn : ∀ y, w (primaryGaloisRep W.variety 3 τ y) = N *ᵥ w y) :
    (∀ x, frameReduction_E10 (fiberModel52A1 A W.variety i law) w e (M *ᵥ x) =
      frameReduction_E10 (fiberModel52A1 A W.variety i law) w e (N *ᵥ x)) ↔
    (let U := fiberModel52A1 A W.variety i law
     letI := quotientModule_J12 U e analytic
     ∀ q : Geo16Quot W.variety,
       quotientLinear_J12 U e analytic (geo16Rep W.variety analytic σ q) =
       quotientLinear_J12 U e analytic (geo16Rep W.variety analytic τ q)) :=
  (frame_matrix90H10 analytic A P W i law b eX eY l left e w σ τ M N hm hn).trans
    (linear_matrix98L10 analytic A P W i law b eX eY l left e w σ τ).symm
end Q473Plus.Effect.RankTables

