import Tate94J10
import Tate94J2
import TateGeo7
import Tate76E3
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix

theorem kernel98L2 {g r s : ℕ} (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) {X Y : AbelianVariety L}
    (P : BinaryProduct X Y) (W : FinitePower P.variety 4)
    (i : W.variety.obj ≅ (Over.pullback (residueSpecMap K L)).obj A.obj)
    (law : ∀ T (x y : W.variety.sections T), fiberSections52A1 A W.variety i T (x + y) =
      fiberSections52A1 A W.variety i T x + fiberSections52A1 A W.variety i T y)
    (dual : ↥(division Y.Points 3) ≃+ (↥(division X.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure L))))
    (eX : (Fin r → ZMod 3) ≃+ ↥(division X.Points 3))
    (eY : (Fin r → ZMod 3) ≃+ ↥(division Y.Points 3))
    (l : Additive (rootsOfUnity 3 (AlgebraicClosure L)) ≃+ ZMod 3)

    (e : (Fin s → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    (w : geometricTate W.variety 3 ≃ₗ[ℤ_[3]] (FourPairs (Fin (2*g)) → ℤ_[3]))
    (σ : Gal L) :
    (∀ q, geo16Rep W.variety analytic σ q = geo16Rep W.variety analytic 1 q) ↔
      σ ∈ (geo7Rep W.variety e).ker := by
  rw [quotient_matrix94J10 analytic A P W i law (dualPair66B2 3 dual)
    eX eY l (left94J2 P W dual l e) e w σ 1]
  rw [← matrix94J2 P W dual eX eY l e σ 1, geo7_kernel,
    metric_marking_fixed W.variety 3 e σ]
  simp only [one_smul]
  constructor
  · exact fun h z => h (e z)
  · intro h x
    obtain ⟨z, rfl⟩ := e.surjective x
    exact h z

theorem reframe98L2 {L : Type} [Field L] (X : AbelianVariety L)
    {r s : ℕ} (e : (Fin r → ZMod 3) ≃+ ↥(division X.Points 3))
    (f : (Fin s → ZMod 3) ≃+ ↥(division X.Points 3)) :
    (geo7Rep X e).ker = (geo7Rep X f).ker := by
  rw [geo7_kernel, geo7_kernel]

end Q473Plus.Effect.RankTables
