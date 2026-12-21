import TateGeo73

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.Main Q473.PrimeBridge

variable {K : Type} [Field K] {A B : AbelianVariety K}
  (P : BinaryProduct A B) (W : FinitePower P.variety 4) (n : ℕ)
  {C : Type*} [AddCommGroup C]
  (b : ↥(division A.Points n) →+ ↥(division B.Points n) →+ C)

noncomputable def geo82Dual :
    ↥(division W.variety.Points n) →+ ↥(division W.variety.Points n) →+ C where
  toFun x := {
    toFun := geo72Pair P W n b x
    map_zero' := by simp [geo72Pair]
    map_add' := geo72Pair_add_right P W n b x }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    change geo72Pair P W n b 0 y = 0
    simp [geo72Pair]
  map_add' x y := by
    apply AddMonoidHom.ext
    intro z
    exact geo72Pair_add_left P W n b x y z

theorem geo82_kernel (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (right : ∀ d, (∀ a, b a d = 0) → d = 0) :
    (geo82Dual P W n b).ker = ⊥ := by
  apply bot_unique
  intro x hx
  change x = 0
  apply geo73_nondegenerate P W n b left right x
  intro y
  change geo82Dual P W n b x = 0 at hx
  exact DFunLike.congr_fun hx y

theorem geo82_standard [NeZero n] {r : ℕ}
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (right : ∀ d, (∀ a, b a d = 0) → d = 0)
    (e : (Fin r → ZMod n) ≃+ ↥(division W.variety.Points n))
    (v : Fin r → ZMod n)
    (hv : ∀ j : Fin r, geo72Pair P W n b (e v) (e (Pi.single j 1)) = 0) :
    v = 0 := by
  apply e.injective
  rw [map_zero]
  apply geo73_nondegenerate P W n b left right
  intro y
  obtain ⟨w, rfl⟩ := e.surjective y
  have expand : w = ∑ j : Fin r, (w j).val • (Pi.single j 1 : Fin r → ZMod n) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val]
    · intro j _ hji
      simp [Pi.smul_apply, Pi.single_apply, Ne.symm hji, hji]
    · simp
  change geo82Dual P W n b (e v) (e w) = 0
  rw [expand, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_nsmul, map_nsmul]
  have hj : geo82Dual P W n b (e v) (e (Pi.single j 1)) = 0 := hv j
  rw [hj, smul_zero]

end Q473Plus.Effect.RankTables
