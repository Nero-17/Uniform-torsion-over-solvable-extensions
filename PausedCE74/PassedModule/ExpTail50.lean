import Mathlib
namespace Q473Plus.Lie.Grid.Model
open Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem exp_tail_coord50 (m n e : ℕ) (hn : 2 ≤ n) (he : e ≤ n-1)
    (u : ℤ_[p]ˣ) (fac : (n.factorial : ℤ_[p]) = (p : ℤ_[p]) ^ e * u.val)
    (z : ℤ_[p]) :
    ∃ y : ℤ_[p], (n.factorial : ℤ_[p]) * ((p : ℤ_[p]) ^ (m+2+m) * y) =
      (p : ℤ_[p]) ^ ((m+2)*n) * z := by
  have h : e + (m+2+m) ≤ (m+2)*n := by
    have hm := Nat.mul_le_mul_left m hn
    rw [Nat.add_mul]
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
  refine ⟨(u⁻¹).val * ((p : ℤ_[p]) ^ t * z), ?_⟩
  rw [fac, ht, pow_add _ (e + (m+2+m)) t, pow_add _ e (m+2+m)]
  calc
    _ = (u.val * (u⁻¹).val) * ((p : ℤ_[p]) ^ e * (p : ℤ_[p]) ^ (m+2+m) *
        (p : ℤ_[p]) ^ t * z) := by ring
    _ = _ := by
      have hu : u.val * (u⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel u)
      rw [hu, one_mul]

theorem exp_tail_sum50 (r : ℕ) (f : ℕ → ℚ_[p]) (z : ℚ_[p]) (hs : HasSum f z)
    (hd : ∀ n, ∃ y : ℤ_[p], f n = (p : ℚ_[p]) ^ r * (y : ℚ_[p])) :
    ∃ y : ℤ_[p], z = (p : ℚ_[p]) ^ r * (y : ℚ_[p]) := by
  have hc : IsClosed (Set.range (fun y : ℤ_[p] => (p : ℚ_[p]) ^ r * (y : ℚ_[p]))) := by
    apply IsCompact.isClosed
    apply isCompact_range
    fun_prop
  change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, f n) atTop (𝓝 z) at hs
  have hz := hc.mem_of_tendsto hs (Eventually.of_forall fun s : Finset ℕ => by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert n s hn ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨v, hv⟩ := hd n
      refine ⟨v + w, ?_⟩
      change (p : ℚ_[p]) ^ r * ((v + w : ℤ_[p]) : ℚ_[p]) = ∑ i ∈ insert n s, f i
      change (p : ℚ_[p]) ^ r * (w : ℚ_[p]) = ∑ i ∈ s, f i at hw
      rw [Finset.sum_insert hn, hv, ← hw, ← mul_add] <;> rfl)
  obtain ⟨y, hy⟩ := hz
  exact ⟨y, hy.symm⟩

end Q473Plus.Lie.Grid.Model

