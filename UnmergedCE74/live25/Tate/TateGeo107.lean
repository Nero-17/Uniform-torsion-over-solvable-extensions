import TateGeo76

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Cad.LevelThree Q473Plus.Cad.TateFrame

variable {K E : Type} [Field K] [Field E] (e : K ≃+* E)
  (A : AbelianVariety K) (p : ℕ)
  {W : ℕ → Type}
  (pair : ∀ n : ℕ, ↥(division A.Points (p ^ n)) →
    ↥(division A.Points (p ^ n)) → W n)
  (reduce : ∀ n : ℕ, W (n+1) → W n)

theorem pair107_down
    (compat : ∀ n x y, pair n (down76 p n x) (down76 p n y) =
      reduce n (pair (n+1) x y))
    (n : ℕ) (x y : ↥(division (model43 e A).variety.Points (p ^ (n+1)))) :
    pair75 e A (p ^ n) (pair n) (down76 p n x) (down76 p n y) =
      reduce n (pair75 e A (p ^ (n+1)) (pair (n+1)) x y) := by
  obtain ⟨a, rfl⟩ := (division64 e A (p ^ (n+1))).surjective x
  obtain ⟨b, rfl⟩ := (division64 e A (p ^ (n+1))).surjective y
  rw [pair76_down, pair75_apply]
  exact compat n a b

theorem pair107_system
    (compat : ∀ n x y, pair n (down76 p n x) (down76 p n y) =
      reduce n (pair (n+1) x y))
    (x y : ∀ n : ℕ, ↥(division (model43 e A).variety.Points (p ^ n)))
    (hx : ∀ n, down76 p n (x (n+1)) = x n)
    (hy : ∀ n, down76 p n (y (n+1)) = y n) (n : ℕ) :
    pair75 e A (p ^ n) (pair n) (x n) (y n) =
      reduce n (pair75 e A (p ^ (n+1)) (pair (n+1)) (x (n+1)) (y (n+1))) := by
  have h := pair107_down e A p pair reduce compat n (x (n+1)) (y (n+1))
  rw [hx n, hy n] at h
  exact h

theorem pair107_nondegenerate [∀ n, One (W n)]
    (nd : ∀ n, fiberNondegenerate (pair n)) (n : ℕ) :
    fiberNondegenerate (pair75 e A (p ^ n) (pair n)) :=
  pair75_nondegenerate e A (p ^ n) (pair n) (nd n)

end Q473Plus.Effect.RankTables
