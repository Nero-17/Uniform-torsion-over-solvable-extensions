import Q473VolumeTwoSidedCofinalPeak
import TowerPolyNormalized

open Filter Module Topology
namespace Q473Plus.Cad

theorem volume_two_sided_hilbert_peak
    {D : Type} [Fintype D] [Nonempty D]
    {H A S : ℕ → Type}
    [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
    [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module ℂ (S k)]
    (r : ℕ) (m φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (bounds : ∀ᶠ k in atTop, ∃ lo hi : ℕ,
      Fintype.card D * lo ≤ finrank ℂ (A k) ∧
      finrank ℂ (A k) ≤ Fintype.card D * hi ∧
      finrank ℂ (H k) ≤ lo + finrank ℂ (S k) ∧
      hi ≤ finrank ℂ (H k) + finrank ℂ (S k))
    (hm : Tendsto m atTop atTop)
    (q : Polynomial ℝ) (hq : q.natDegree ≤ r)
    (hilb : ∀ᶠ k in atTop, (finrank ℂ (S k) : ℝ) = q.eval (m k : ℝ))
    {c : ℝ} (base : Tendsto (fun k => ((r+1).factorial : ℝ) /
      (m (φ k) : ℝ)^(r+1) * finrank ℂ (H (φ k))) atTop (𝓝 c)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      c - ε < ((r+1).factorial : ℝ) / (m (φ k) : ℝ)^(r+1) *
        finrank ℂ (A (φ k)) / Fintype.card D := by
  have hd : q.natDegree < r + 1 := Nat.lt_succ_of_le hq
  have h := tower_poly_normalized hm q (r + 1) hd.le
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd] at h
  have small : Tendsto (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (S k)) atTop (𝓝 0) := by
    have hmul := h.const_mul ((r+1).factorial : ℝ)
    rw [mul_zero] at hmul
    apply hmul.congr'
    filter_upwards [hilb] with k hk
    rw [hk]
    ring
  intro ε hε
  exact (volume_two_sided_cofinal_peak (D := D) (H := H) (A := A) (S := S)
    r m φ hφ bounds small base ε hε).mono fun _ hk => hk.1

end Q473Plus.Cad
