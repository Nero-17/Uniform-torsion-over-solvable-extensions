import TateGeo75

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Cad.LevelThree

variable {K E : Type} [Field K] [Field E] (e : K ≃+* E)
  (A : AbelianVariety K) (p n : ℕ)

def down76 {M : Type} [AddCommGroup M]
    (x : ↥(division M (p ^ (n+1)))) : ↥(division M (p ^ n)) :=
  ⟨p • x.val, by
    change p ^ n • p • x.val = 0
    rw [← mul_smul, ← pow_succ]
    exact x.property⟩

theorem division76_down (x : ↥(division A.Points (p ^ (n+1)))) :
    division64 e A (p ^ n) (down76 p n x) =
      down76 p n (division64 e A (p ^ (n+1)) x) := by
  apply Subtype.ext
  exact map_nsmul (points43 e A) p x.val

theorem division76_down_inv
    (y : ↥(division (model43 e A).variety.Points (p ^ (n+1)))) :
    (division64 e A (p ^ n)).symm (down76 p n y) =
      down76 p n ((division64 e A (p ^ (n+1))).symm y) := by
  apply Subtype.ext
  exact map_nsmul (points43 e A).symm p y.val

theorem pair76_down {W : Type}
    (pair : ↥(division A.Points (p ^ n)) → ↥(division A.Points (p ^ n)) → W)
    (x y : ↥(division A.Points (p ^ (n+1)))) :
    pair75 e A (p ^ n) pair (down76 p n (division64 e A (p ^ (n+1)) x))
      (down76 p n (division64 e A (p ^ (n+1)) y)) =
      pair (down76 p n x) (down76 p n y) := by
  rw [← division76_down, ← division76_down, pair75_apply]

end Q473Plus.Effect.RankTables

