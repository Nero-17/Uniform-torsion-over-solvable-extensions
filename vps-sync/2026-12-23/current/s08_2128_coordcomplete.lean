import s08_2128_aux

namespace Q473.Homotopy2128

open Filter Topology

variable {K I J : Type*} [NormedField K] [CompleteSpace K] {ρ : ℝ}

def Coord (ρ : ℝ) (k : ℕ) (x y : I → K) : Prop :=
  ∀ i, ‖x i - y i‖ ≤ ρ ^ k

def Res (ρ : ℝ) (R : (I → K) → J → K) (k : ℕ) (x : I → K) : Prop :=
  ∀ j, ‖R x j‖ ≤ ρ ^ k

/-- Passing the closed bound to each limit keeps the same threshold k
for every coordinate, even without finiteness of the index set. -/
theorem coord_complete (hρ : 0 < ρ) (h1 : ρ < 1) (u : ℕ → I → K)
    (hu : ∀ k m n, k ≤ m → m ≤ n → Coord ρ k (u m) (u n)) :
    ∃ b, ∀ k, ∃ N, ∀ n, N ≤ n → Coord ρ k (u n) b := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le h1
  have hc (i : I) : CauchySeq (fun n => u n i) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨k, hk⟩ := (hp.eventually (gt_mem_nhds hε)).exists
    refine ⟨k, fun n hn => ?_⟩
    change dist (u n i) (u k i) < ε
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt (hu k k n le_rfl hn i) hk
  choose b hb using fun i => cauchySeq_tendsto_of_complete (hc i)
  refine ⟨b, fun k => ⟨k, fun n hn i => ?_⟩⟩
  rw [← dist_eq_norm]
  have hlim : Tendsto (fun m => dist (u n i) (u m i)) atTop (𝓝 (dist (u n i) (b i))) :=
    tendsto_const_nhds.dist (hb i)
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [dist_eq_norm]
  exact hu k n m hn hm i

theorem coord_sep (hρ : 0 < ρ) (h1 : ρ < 1) (R : (I → K) → J → K)
    (y : I → K) (hy : ∀ k, Res ρ R k y) : R y = 0 := by
  funext j
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le h1
  have hz : ‖R y j‖ ≤ 0 := ge_of_tendsto' hp (fun k => hy k j)
  exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))

theorem iterate_coord_limit (hρ : 0 < ρ) (h1 : ρ < 1) (s : ℕ) (hs : 0 < s)
    (R : (I → K) → J → K) (H : ℕ → (I → K) → Prop)
    (bounded lambdaUpper : (I → K) → Prop) (F : (I → K) → I → K) (a : I → K)
    (trans : ∀ k (x y z : I → K), Coord ρ k x y → Coord ρ k y z → Coord ρ k x z)
    (initR : Res ρ R (10*s) a) (initH : H (4*s) a)
    (initB : bounded a) (initL : lambdaUpper a)
    (corr : ∀ r x, 10*s ≤ r → Res ρ R r x → Coord ρ (r-s) x (F x))
    (linear : ∀ k x y, Coord ρ (k+s) x y → H k x → H k y)
    (expand : ∀ r x, 10*s ≤ r → H (4*s) x → Res ρ R r x →
      Res ρ R (min (r+4*s) (2*r-2*s)) (F x))
    (stableB : ∀ x y, Coord ρ (9*s) x y → bounded x → bounded y)
    (stableL : ∀ x y, Coord ρ (9*s) x y → lambdaUpper x → lambdaUpper y)
    (cont : ∀ k x y, Coord ρ (k+s) x y → Res ρ R (k+s) x → Res ρ R k y) :
    ∃ u : ℕ → I → K, ∃ b, u 0 = a ∧ (∀ n, u (n+1) = F (u n)) ∧
      (∀ n, H (4*s) (u n) ∧ Res ρ R (10*s+n) (u n)) ∧
      (∀ k, ∃ N, ∀ n, N ≤ n → Coord ρ k (u n) b) ∧
      R b = 0 ∧ bounded b ∧ lambdaUpper b := by
  have refl (k : ℕ) (x : I → K) : Coord ρ k x x := by
    intro i
    rw [sub_self, norm_zero]
    exact pow_nonneg hρ.le k
  have weak (k j : ℕ) (x y : I → K) (h : k ≤ j) (hc : Coord ρ j x y) :
      Coord ρ k x y := fun i => (hc i).trans (pow_le_pow_of_le_one hρ.le h1.le h)
  have down (k j : ℕ) (x : I → K) (h : k ≤ j) (hr : Res ρ R j x) :
      Res ρ R k x := fun i => (hr i).trans (pow_le_pow_of_le_one hρ.le h1.le h)
  exact iterate_limit s hs (Coord ρ) (Res ρ R) H bounded lambdaUpper (fun y => R y = 0)
    F a refl trans weak (coord_complete hρ h1) initR initH initB initL corr linear
    expand down stableB stableL cont (coord_sep hρ h1 R)

end Q473.Homotopy2128
