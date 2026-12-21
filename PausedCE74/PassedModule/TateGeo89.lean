import TateGeo72

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.Main Q473.ITateProd Q473.PrimeBridge

variable {K : Type} [Field K] {A B : AbelianVariety K}
  (P : BinaryProduct A B) (W : FinitePower P.variety 4)
  {C : Type*} [AddCommGroup C] (p : ℕ)
  (b : ∀ k : ℕ, ↥(division A.Points (p ^ k)) →+ ↥(division B.Points (p ^ k)) →+ C)
  (t : C →+ C)
  (law : ∀ (k : ℕ) (a : division A.Points (p ^ (k+1)))
    (d : division B.Points (p ^ (k+1))) (u : division A.Points (p ^ k))
    (v : division B.Points (p ^ k)), u.val = p • a.val → v.val = p • d.val →
      t (b (k+1) a d) = b k u v)
  (x y : ∀ k : ℕ, ↥(division W.variety.Points (p ^ k)))
  (hx : ∀ k, (x k).val = p • (x (k+1)).val)
  (hy : ∀ k, (y k).val = p • (y (k+1)).val)

include law hx hy in
theorem geo89Step (k : ℕ) :
    t (geo72Pair P W (p ^ (k+1)) (b (k+1)) (x (k+1)) (y (k+1))) =
      geo72Pair P W (p ^ k) (b k) (x k) (y k) := by
  unfold geo72Pair
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have ex := congrArg (geo40Product P W) (hx k)
  have ey := congrArg (geo40Product P W) (hy k)
  rw [map_nsmul] at ex ey
  rw [map_sub]
  exact congrArg₂ (fun a d : C => a - d)
    (law k _ _ _ _ (congrArg (fun f => (f j).1) ex) (congrArg (fun f => (f j).2) ey))
    (law k _ _ _ _ (congrArg (fun f => (f j).1) ey) (congrArg (fun f => (f j).2) ex))

include law hx hy in
theorem geo89First (k : ℕ) :
    (t^[k]) (geo72Pair P W (p ^ (k+1)) (b (k+1)) (x (k+1)) (y (k+1))) =
      geo72Pair P W (p ^ 1) (b 1) (x 1) (y 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, geo89Step P W p b t law x y hx hy (k+1)]
    exact ih

end Q473Plus.Effect.RankTables
