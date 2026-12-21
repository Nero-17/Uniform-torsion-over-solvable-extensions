import TateGeo72
import TateGeo107
import TateGeo91

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.Main Q473.ITateProd Q473.PrimeBridge
open Q473Plus.Cad.LevelThree
variable {K E L : Type} [Field K] [Field E] [Field L] (e : K ≃+* E)
  {A B : AbelianVariety K} (P : BinaryProduct A B) (W : FinitePower P.variety 4)
  (p : ℕ) (b : ∀ n : ℕ, ↥(division A.Points (p^n)) →+
    ↥(division B.Points (p^n)) →+ Additive (rootsOfUnity (p^n) L))
  (incl : ∀ n : ℕ, ↥(division B.Points (p^n)) → ↥(division B.Points (p^(n+1))))
  (slot : ∀ n x z, geo89Incl L (p^(n+1)) (b (n+1) x (incl n z)) =
    geo89Incl L (p^n) (b n (down76 p n x) z))
  (link : ∀ n y, incl n (down76 p n y) = p • y)

include slot link in
theorem geo127_mu (n : ℕ) (x : ↥(division A.Points (p^(n+1))))
    (y : ↥(division B.Points (p^(n+1)))) :
    b n (down76 p n x) (down76 p n y) = rootDown91 p n (b (n+1) x y) := by
  apply geo89Incl_injective (L := L) (p^n)
  rw [← slot n x (down76 p n y), link n y, map_nsmul, map_nsmul]
  rfl

variable (coords : ∀ n (x : ↥(division W.variety.Points (p^(n+1)))) (j : Fin 4),
    geo61Division P W (p^n) (down76 p n x) j =
      (down76 p n (geo61Division P W (p^(n+1)) x j).1,
       down76 p n (geo61Division P W (p^(n+1)) x j).2))

include slot link coords in
theorem geo127_product (n : ℕ) (x y : ↥(division W.variety.Points (p^(n+1)))) :
    geo72Pair P W (p^n) (b n) (down76 p n x) (down76 p n y) =
      rootDown91 p n (geo72Pair P W (p^(n+1)) (b (n+1)) x y) := by
  unfold geo72Pair
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coords n x j, coords n y j, map_sub]
  exact congrArg₂ (· - ·) (geo127_mu p b incl slot link n _ _)
    (geo127_mu p b incl slot link n _ _)

include slot link coords in
theorem geo127_descent (n : ℕ)
    (x y : ↥(division (model43 e W.variety).variety.Points (p^(n+1)))) :
    pair75 e W.variety (p^n) (geo72Pair P W (p^n) (b n)) (down76 p n x) (down76 p n y) =
      rootDown91 p n (pair75 e W.variety (p^(n+1)) (geo72Pair P W (p^(n+1)) (b (n+1))) x y) :=
  pair107_down (W := fun i => Additive (rootsOfUnity (p^i) L)) e W.variety p
    (fun i => geo72Pair P W (p^i) (b i)) (fun i => rootDown91 p i)
    (geo127_product P W p b incl slot link coords) n x y

end Q473Plus.Effect.RankTables
