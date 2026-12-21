import Tate72D7
import TateGeo1

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables
open Q473Plus.Cad.LevelThree Q473Plus.Cad.Fiber7

variable {K L : Type} [Field K] [NumberField K] [Field L]
  {A B : AbelianVariety K} (P : BinaryProduct A B) (W : FinitePower P.variety 4)
  (analytic : GeometricUniformisation)

include analytic in
theorem geometricDown76E7 (V : AbelianVariety K) (n : ℕ) :
    Function.Surjective (down76 (M := V.Points) 3 n) := by
  intro x
  obtain ⟨y, hy⟩ := points_mul_surjective473 V analytic (p := 3) (by decide) x.val
  change (3 : ℕ) • y = x.val at hy
  have h : (3 : ℕ)^(n+1) • y = 0 := by
    rw [pow_succ, mul_smul, hy]
    exact x.property
  exact ⟨⟨y, h⟩, Subtype.ext hy⟩

variable (b : ∀ n : ℕ, ↥(division A.Points (3^n)) →+
    ↥(division B.Points (3^n)) →+ Additive (rootsOfUnity (3^n) L))

include analytic in
theorem uniqueGeometric76E7 (n : ℕ) :
    ∃! q : ↥(division W.variety.Points (3^n)) → ↥(division W.variety.Points (3^n)) →
        Additive (rootsOfUnity (3^n) L), ∀ a c,
      q (down76 3 n a) (down76 3 n c) =
        rootDown91 3 n (geo72Pair P W (3^(n+1)) (b (n+1)) a c) :=
  uniquePair72D7 P W 3 n (b (n+1)) (geometricDown76E7 analytic W.variety n)

include analytic in
theorem identifyGeometric76E7
    (slot : ∀ n x z, geo89Incl L (3^(n+1)) (b (n+1) x (incl66B7 B.Points 3 n z)) =
      geo89Incl L (3^n) (b n (down76 3 n x) z))
    (n : ℕ) (q : ↥(division W.variety.Points (3^n)) → ↥(division W.variety.Points (3^n)) →
      Additive (rootsOfUnity (3^n) L))
    (hq : ∀ a c, q (down76 3 n a) (down76 3 n c) =
      rootDown91 3 n (geo72Pair P W (3^(n+1)) (b (n+1)) a c)) :
    q = geo72Pair P W (3^n) (b n) :=
  (uniqueGeometric76E7 P W analytic b n).unique hq (product66B7 P W 3 b slot n)

end Q473Plus
