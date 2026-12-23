import Mathlib
import s02_335_integral_series_action

namespace Q473.IntegralSeries335
open Matrix

variable (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

theorem uniform_series_level (K : ℕ → Subgroup G) (anti : Antitone K)
    (closed : ∀ n, IsClosed (K n : Set G))
    (x : G → Matrix ι ι ℤ_[p]) (hx : Continuous x)
    (fixes : ∀ g ∈ ⋂ n, (K n : Set G), ∀ v, x g *ᵥ v = v) :
    ∃ m : ℕ, ∀ n ≥ m,
      ∃ Y : K n → Matrix ι ι ℤ_[p],
        (∀ g : K n, x g.val - 1 = (p : ℤ_[p])^2 • Y g) ∧
        ∃ (B : K n → Matrix ι ι ℤ_[p]) (u : K n → (Matrix ι ι ℤ_[p])ˣ),
          (∀ g : K n, HasSum (fun k : ℕ => ((-1 : ℚ_[p])^k / ((k+1 : ℕ) : ℚ_[p])) •
            ((x g.val - 1).map (algebraMap ℤ_[p] ℚ_[p]))^(k+1))
            ((B g).map (algebraMap ℤ_[p] ℚ_[p]))) ∧
          (∀ g : K n, B g = (x g.val - 1) * (u g : Matrix ι ι ℤ_[p])) ∧
          (⨆ g : K n, LinearMap.range (Matrix.toLin' (x g.val - 1))) =
            ⨆ M : Submodule.span ℤ_[p] (Set.range B), LinearMap.range (Matrix.toLin' M.val) := by
  classical
  let U : Set G := {g | ∀ i j : ι, (p : ℤ_[p])^2 ∣
    x g i j - (1 : Matrix ι ι ℤ_[p]) i j}
  have ho : IsOpen U := by
    have he : U = ⋂ i : ι, ⋂ j : ι, (fun g => x g i j) ⁻¹'
        Metric.closedBall ((1 : Matrix ι ι ℤ_[p]) i j) ((p : ℝ)^(-(2 : ℤ))) := by
      ext g
      simp only [U, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage,
        Metric.mem_closedBall, dist_eq_norm]
      simp only [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
      norm_num
    rw [he]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have hp : 0 < p := Nat.Prime.pos (Fact.out : Nat.Prime p)
    have hn : (p : ℝ)^(-(2 : ℤ)) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hp.ne')
    exact (IsUltrametricDist.isOpen_closedBall _ hn).preimage
      ((continuous_apply j).comp ((continuous_apply i).comp
        (show Continuous (fun g => (x g : ι → ι → ℤ_[p])) from hx)))
  have deep : ∃ m : ℕ, (K m : Set G) ⊆ U := by
    by_contra bad
    let C : ℕ → Set G := fun m => (K m : Set G) ∩ Uᶜ
    have hc : ∀ m, IsClosed (C m) := fun m => (closed m).inter ho.isClosed_compl
    have ne : ∀ m, (C m).Nonempty := by
      intro m
      obtain ⟨g,hg,hu⟩ := Set.not_subset.mp (show ¬ (K m : Set G) ⊆ U from
        fun h => bad ⟨m,h⟩)
      exact ⟨g,hg,hu⟩
    have mono : ∀ m, C (m+1) ⊆ C m :=
      fun m _ h => ⟨anti (Nat.le_succ m) h.1,h.2⟩
    obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      C mono ne (hc 0).isCompact hc
    have hi : g ∈ ⋂ m, (K m : Set G) :=
      Set.mem_iInter.mpr fun m => (Set.mem_iInter.mp hg m).1
    have hid : x g = 1 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [fixes g hi, Matrix.one_mulVec]
    apply (Set.mem_iInter.mp hg 0).2
    intro i j
    rw [hid, sub_self]
    exact dvd_zero _
  obtain ⟨m,hm⟩ := deep
  refine ⟨m, fun n hn => ?_⟩
  have divs (g : K n) : ∀ i j : ι, (p : ℤ_[p])^2 ∣
      x g.val i j - (1 : Matrix ι ι ℤ_[p]) i j := hm (anti hn g.property)
  have lift (g : K n) : ∃ A : Matrix ι ι ℤ_[p], x g.val - 1 = (p : ℤ_[p])^2 • A := by
    choose a ha using divs g
    exact ⟨Matrix.of a, Matrix.ext ha⟩
  choose Y hY using lift
  exact ⟨Y, hY, integral_series_action p (fun g : K n => x g.val) Y hY⟩

#print axioms uniform_series_level
end Q473.IntegralSeries335
