import Q473VolumeClopenSupport
import Q473VolumeMarkedEquation

namespace Q473Plus.Cad

variable {R : Type*} [CommRing R]

private theorem markedThick_one_not_mem (p : PrimeSpectrum R) : (1 : R) ∉ p.asIdeal := by
  intro h
  apply p.isPrime.ne_top
  apply top_unique
  intro y _
  simpa only [mul_one] using p.asIdeal.mul_mem_left y h

theorem markedThick_mem (p : PrimeSpectrum R) (x : R) (m : ℕ) (hm : 0 < m) :
    x ^ m ∈ p.asIdeal ↔ x ∈ p.asIdeal := by
  induction m with
  | zero => omega
  | succ n ih =>
    rw [pow_succ]
    constructor
    · intro h
      rcases p.isPrime.mem_or_mem h with hn | hx
      · cases n with
        | zero =>
          rw [pow_zero] at hn
          exact (markedThick_one_not_mem p hn).elim
        | succ k => exact (ih (Nat.succ_pos k)).mp hn
      · exact hx
    · exact fun hx => p.asIdeal.mul_mem_left _ hx

theorem markedThick_clopen {ι : Type*} [Finite ι] (x : R)
    (C : ι → Set (PrimeSpectrum R)) (hc : ∀ i, IsClosed (C i))
    (cover : ∀ p : PrimeSpectrum R, x ∈ p.asIdeal → ∃ i, p ∈ C i)
    (unique : ∀ p i j, p ∈ C i → p ∈ C j → i = j)
    (S : Set ι) (m : ℕ) (hm : 0 < m) :
    IsClopen (⋃ i : S, {p : ↥{p : PrimeSpectrum R | x ^ m ∈ p.asIdeal} |
      p.val ∈ C i.val}) := by
  refine volumeMarkedClopen
    (fun i => {p : ↥{p : PrimeSpectrum R | x ^ m ∈ p.asIdeal} | p.val ∈ C i})
    (fun i => (hc i).preimage continuous_subtype_val) ?_ ?_ S
  · intro p
    exact cover p.val ((markedThick_mem p.val x m hm).mp p.property)
  · intro p i j hi hj
    exact unique p.val i j hi hj

theorem markedThick_chart (a : Prop) (x : R) (m : ℕ) (hm : 0 < m)
    (p : PrimeSpectrum R) :
    markedLocalEquation a x ^ m ∈ p.asIdeal ↔ a ∧ x ∈ p.asIdeal := by
  rw [markedThick_mem p _ m hm]
  by_cases ha : a
  · simp [markedLocalEquation, ha]
  · have h : (1 : R) ∉ p.asIdeal :=
      markedThick_one_not_mem p
    simp [markedLocalEquation, ha, h]

theorem markedThick_restriction (a : Prop) (x : R) (m : ℕ) (t : R) :
    t ∈ Ideal.span ({markedLocalEquation a x ^ m} : Set R) ↔
      (a → t ∈ Ideal.span ({x ^ m} : Set R)) := by
  by_cases ha : a <;> simp [markedLocalEquation, ha, Ideal.mem_span_singleton]

end Q473Plus.Cad
