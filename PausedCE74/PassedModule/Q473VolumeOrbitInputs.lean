import Q473VolumeGeometricFixed
import TowerPolyNormalized
open Filter Topology Module
namespace Q473Plus.Cad
open Fin.CommRing in
theorem volume_disc_orbit_turn {D : Type} (σ : Equiv.Perm D)
    (e : ℕ) [NeZero e] (start : D) (chart : Fin e → D)
    (orbit : ∀ j : Fin e, chart j = (σ ^ j.val) start)
    (period : (σ ^ e) start = start) :
    ∀ j : Fin e, σ (chart j) = chart (j + 1) := by
  intro j
  rw [orbit, orbit, ← Equiv.Perm.mul_apply, ← pow_succ']
  have v : (j + 1 : Fin e).val = (j.val + 1) % e := by
    have h : (j.val : Fin e) = j := by
      rw [Fin.ext_iff, Fin.val_natCast, Nat.mod_eq_of_lt j.isLt]
    rw [← Fin.val_natCast, Nat.cast_succ, h]
  rw [v]
  by_cases h : j.val + 1 < e
  · rw [Nat.mod_eq_of_lt h]
  · have he : j.val + 1 = e := by omega
    simp only [he, Nat.mod_self, pow_zero, period, Equiv.Perm.one_apply]

theorem volume_pages_action {G D : Type} [Group G] [MulAction G D]
    (N : Subgroup G) (pages : (G ⧸ N) ≃ D) (base : D)
    (hp : ∀ g : G, pages (g : G ⧸ N) = g • base)
    (γ : G) (x : G ⧸ N) :
    pages (γ • x) = γ • pages x := by
  refine Quotient.inductionOn x ?_
  intro g
  change pages ((γ * g : G) : G ⧸ N) = γ • pages (g : G ⧸ N)
  rw [hp, hp, mul_smul]

theorem volume_cut_hilbert_zero {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (r : ℕ) (q : Polynomial ℝ) (hq : q.natDegree ≤ r)
    (rank : ℕ → ℕ) (hilb : ∀ᶠ k in atTop, (rank k : ℝ) = q.eval (m k : ℝ)) :
    Tendsto (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      rank k) atTop (𝓝 0) := by
  have hd := Nat.lt_succ_of_le hq
  have h := tower_poly_normalized hm q (r+1) hd.le
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd] at h
  have hmul := h.const_mul ((r+1).factorial : ℝ)
  rw [mul_zero] at hmul
  apply hmul.congr'
  filter_upwards [hilb] with k hk
  rw [hk]
  ring
#print axioms volume_disc_orbit_turn
#print axioms volume_pages_action
#print axioms volume_cut_hilbert_zero
end Q473Plus.Cad
