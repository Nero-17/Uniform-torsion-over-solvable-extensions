import TateGeo72

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.Main Q473.PrimeBridge

variable {K : Type} [Field K] {A B : AbelianVariety K}
  (P : BinaryProduct A B) (W : FinitePower P.variety 4) (n : ℕ)
  {C : Type*} [AddCommGroup C]
  (b : ↥(division A.Points n) →+ ↥(division B.Points n) →+ C)

theorem geo73_equivariant (σ : Field.absoluteGaloisGroup K) (u : C →+ C)
    (hb : ∀ (a a' : division A.Points n) (d d' : division B.Points n),
      a'.val = σ • a.val → d'.val = σ • d.val → b a' d' = u (b a d))
    (x x' y y' : division W.variety.Points n)
    (hx : x'.val = σ • x.val) (hy : y'.val = σ • y.val) :
    geo72Pair P W n b x' y' = u (geo72Pair P W n b x y) := by
  rw [geo72Pair_apply, geo72Pair_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have ex := geo61Galois P W n σ x x' hx j
  have ey := geo61Galois P W n σ y y' hy j
  rw [map_sub]
  exact congrArg₂ (· - ·)
    (hb _ _ _ _ (congrArg Prod.fst ex) (congrArg Prod.snd ey))
    (hb _ _ _ _ (congrArg Prod.fst ey) (congrArg Prod.snd ex))

theorem geo73_test (x : division W.variety.Points n) (j : Fin 4)
    (a : division A.Points n) (d : division B.Points n) :
    geo72Pair P W n b x ((geo61Division P W n).symm
      (fun k => if k = j then (a,d) else 0)) =
      b (geo61Division P W n x j).1 d - b a (geo61Division P W n x j).2 := by
  rw [geo72Pair_apply, AddEquiv.apply_symm_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ h
    simp [h]
  · simp

theorem geo73_nondegenerate
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (right : ∀ d, (∀ a, b a d = 0) → d = 0)
    (x : division W.variety.Points n)
    (hx : ∀ y, geo72Pair P W n b x y = 0) : x = 0 := by
  apply (geo61Division P W n).injective
  rw [map_zero]
  funext j
  apply Prod.ext
  · apply left
    intro d
    have h := geo73_test P W n b x j 0 d
    rw [hx] at h
    simpa using h.symm
  · apply right
    intro a
    have h := geo73_test P W n b x j a 0
    rw [hx] at h
    simpa using h.symm

end Q473Plus.Effect.RankTables
