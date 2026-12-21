import TateGeo136
import TateGeo129

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix

noncomputable def sectionComparison137
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (D U : PullbackModel A (residueSpecMap K L))
    (V : AbelianVariety L) (hu : U.variety = V) :
    { f : GroundMap V D.variety // Function.Bijective f.pts } := by
  subst V
  exact ⟨compareModel136 D U, compareModelBijective136 D U (geometricSpec L)⟩

theorem pullback_model_frame_image137 {g p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g) (D : PullbackModel A (residueSpecMap K L))
    {X Y : AbelianVariety L} (P : BinaryProduct X Y) (W : FinitePower P.variety 4)
    (U : PullbackModel A (residueSpecMap K L)) (hu : U.variety = W.variety)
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
      ∀ s : Gal L, ((∀ x : division W.variety.Points 3,
      (show Gal K from residueRestriction K L s) • residuePointEquiv D ((sectionComparison137 D U W.variety hu).val.pts x.val) =
        residuePointEquiv D ((sectionComparison137 D U W.variety hu).val.pts x.val)) ↔
      ∀ i j : Fin r, ∀ y : division W.variety.Points 3,
        y.val = s • (e (Pi.single i 1)).val →
        geo89Incl (AlgebraicClosure L) 3 (geo72Pair P W 3 b y (e (Pi.single j 1))) =
        geo89Incl (AlgebraicClosure L) 3
          (geo72Pair P W 3 b (e (Pi.single i 1)) (e (Pi.single j 1)))) := by
  exact pullback_frame_image129 analytic A dim D P W
    (sectionComparison137 D U W.variety hu).val
    (sectionComparison137 D U W.variety hu).property b left right e

end Q473Plus.Effect.RankTables
