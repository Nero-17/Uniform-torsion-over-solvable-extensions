import s01_x111_order_correction
import s01_x111_common_phase
import s01_x111_pair_a
import s01_x111_pair_b

namespace Q473.CE74.ActualPeriod111
open CommonPhase111

def E (M : ℕ → ℕ) (a : ℕ → ℚ) (p h : ℕ) : ℚ :=
  (padicValNat p (M h) : ℚ) - a p * 2 ^ h

noncomputable def T (M : ℕ → ℕ) (a : ℕ → ℚ) (S : Finset ℕ) (h : ℕ) : ℝ :=
  Real.log (M h : ℝ) - (∑ p ∈ S, (a p : ℝ) * Real.log p) * 2 ^ h

def Shift {α : Type} (f : ℕ → α) (d : ℕ) : Prop :=
  ∃ N, ∀ h ≥ N, f (h + d) = f h

theorem actual_period_join (M q N : ℕ → ℕ) (a : ℕ → ℚ) (S : Finset ℕ)
    (pos : ∀ h, 0 < M h) (prime : ∀ p ∈ S, Nat.Prime p)
    (cover : ∀ h, (M h).primeFactors ⊆ S)
    (period : ∀ p ∈ S, 0 < q p)
    (step : ∀ p ∈ S, ∀ h : ℕ, N p ≤ h →
      (padicValNat p (M (h + q p)) : ℚ) - padicValNat p (M h) =
      ((2 : ℚ) ^ q p - 1) * a p * 2 ^ h) :
    ∃ (c : ℕ → ℕ → ℚ) (H : ℕ) (m : ↥S → ℕ),
      (∀ p ∈ S, Function.Periodic (c p) (q p)) ∧
      (∀ h ≥ H, (∀ p ∈ S, E M a p h = c p h) ∧
        T M a S h = ∑ p ∈ S, (c p h : ℝ) * Real.log p) ∧
      (∀ p : ↥S, IsLeast {r : ℕ | 0 < r ∧ Shift (E M a p.val) r} (m p)) ∧
      ∀ d, Shift (T M a S) d → ∀ p : ↥S,
        (∀ h ≥ H, E M a p.val (h+d) = E M a p.val h) ∧ m p ∣ d := by
  classical
  obtain ⟨c, per, H, hc⟩ := OrderCorrection111.order_correction M q N a S pos prime cover period step
  have eq (p : ℕ) (hp : p ∈ S) (h : ℕ) (hh : H ≤ h) : E M a p h = c p h := by
    unfold E
    rw [(hc h hh).1 p hp]
    ring
  have ex (p : ↥S) : ∃ r : ℕ, 0 < r ∧ ∀ n, c p.val (n+r) = c p.val n :=
    ⟨q p.val, period _ p.property, per _ p.property⟩
  let m := fun p : ↥S => Nat.find (ex p)
  have spec (p : ↥S) : 0 < m p ∧ ∀ n, c p.val (n+m p) = c p.val n :=
    Nat.find_spec (ex p)
  have dvd (p : ↥S) (d : ℕ) (hd : Shift (c p.val) d) : m p ∣ d := by
    apply X111.least_period_dvd (spec p).1 (spec p).2 _ hd
    intro r hr he
    exact Nat.find_min' (ex p) ⟨hr, he⟩
  refine ⟨c,H,m,per,?_,?_,?_⟩
  · intro h hh
    exact ⟨fun p hp => eq p hp h hh, (hc h hh).2⟩
  · intro p
    refine ⟨⟨(spec p).1, H, ?_⟩, ?_⟩
    · intro h hh
      rw [eq _ p.property (h+m p) (by omega), eq _ p.property h hh, (spec p).2]
    · rintro r ⟨hr, J, hJ⟩
      apply Nat.le_of_dvd hr
      apply dvd
      refine ⟨max H J, ?_⟩
      intro h hh
      rw [← eq _ p.property (h+r) (by omega), ← eq _ p.property h (by omega)]
      exact hJ h (by omega)
  · rintro d ⟨J,hJ⟩
    let w := fun p : ℕ => Real.log (p : ℝ)
    have total (h : ℕ) (hh : H ≤ h) : T M a S h = weighted S c w h := by
      refine ((hc h hh).2).trans ?_
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    have tail (h : ℕ) (hh : max H J ≤ h) : weighted S c w (h+d) = weighted S c w h := by
      rw [← total (h+d) (by omega), ← total h (by omega)]
      exact hJ h (by omega)
    have allh := global_shift S q c period (fun p hp => per p hp) w (max H J) d tail
    have attached (h : ℕ) :
        ∑ p ∈ S.attach, (c p.val h : ℝ) * Real.log (p.val : ℝ) = weighted S c w h := by
      refine (Finset.sum_attach S (fun p => (c p h : ℝ) * Real.log (p : ℝ))).trans ?_
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    intro p
    have localShift (h : ℕ) : c p.val (h+d) = c p.val h := by
      apply PrimeLog.phase_eq (fun i : ↥S => i.val) (fun i => prime _ i.property)
        Subtype.val_injective S.attach (fun i => c i.val (h+d)) (fun i => c i.val h)
        _ p (Finset.mem_attach _ _)
      exact (attached (h+d)).trans ((allh h).trans (attached h).symm)
    refine ⟨?_, dvd p d ⟨0, fun h _ => localShift h⟩⟩
    intro h hh
    rw [eq _ p.property (h+d) (by omega), eq _ p.property h hh, localShift]

end Q473.CE74.ActualPeriod111
