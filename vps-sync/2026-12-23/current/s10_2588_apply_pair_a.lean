import Mathlib

namespace Q473.CE74.LogBoundary

variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*}
    (t : ι → R) (prime : ∀ i, Prime (t i))
    (distinct : ∀ i j, i ≠ j → ¬ t i ∣ t j)

include prime distinct in
theorem simultaneous (s : Finset ι) (m : ℕ) (a : R)
    (vanish : ∀ i ∈ s, ∃ u : R, ¬ t i ∣ u ∧ t i ^ m ∣ u * a) :
    (∏ i ∈ s, t i ^ m) ∣ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨u, hu, h⟩ := vanish i (Finset.mem_insert_self _ _)
    have hpow := (prime i).pow_dvd_of_dvd_mul_left m hu h
    obtain ⟨b, hb⟩ := ih (fun j hj => vanish j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, mul_comm]
    rw [hb] at hpow
    have hn : ¬ t i ∣ ∏ j ∈ s, t j ^ m := by
      apply (prime i).not_dvd_finsetProd
      intro j hj hd
      exact distinct i j (by rintro rfl; exact hi hj) ((prime i).dvd_of_dvd_pow hd)
    obtain ⟨c, hc⟩ := (prime i).pow_dvd_of_dvd_mul_left m hn hpow
    exact ⟨c, by rw [hb, hc, mul_assoc]⟩

include prime distinct in
theorem regularCoefficient (s : Finset ι) (m : ℕ) (a : R)
    (vanish : ∀ i ∈ s, ∃ u : R, ¬ t i ∣ u ∧ t i ^ m ∣ u * a) :
    ∃! b : R, a = (∏ i ∈ s, t i) ^ m * b := by
  have h := simultaneous t prime distinct s m a vanish
  rw [Finset.prod_pow] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨b, hb, fun c hc => mul_left_cancel₀
    (pow_ne_zero m (Finset.prod_ne_zero_iff.mpr fun i _ => (prime i).ne_zero))
    (hc.symm.trans hb)⟩

include prime distinct in
theorem logGenerator {V : Type*} [AddCommGroup V] [Module R V]
    (s : Finset ι) (m : ℕ) (a : R)
    (vanish : ∀ i ∈ s, ∃ u : R, ¬ t i ∣ u ∧ t i ^ m ∣ u * a)
    (logFrame : R ≃ₗ[R] V) :
    ∃! b : R, logFrame a = b • logFrame ((∏ i ∈ s, t i) ^ m) := by
  obtain ⟨b, hb, uniq⟩ := regularCoefficient t prime distinct s m a vanish
  refine ⟨b, ?_, ?_⟩
  · rw [hb, mul_comm]
    exact logFrame.map_smul b _
  · intro c hc
    have eq := logFrame.injective (hc.trans (logFrame.map_smul c ((∏ i ∈ s, t i) ^ m)).symm)
    change a = c * ((∏ i ∈ s, t i) ^ m) at eq
    exact uniq c (eq.trans (mul_comm _ _))

end Q473.CE74.LogBoundary

#print axioms Q473.CE74.LogBoundary.logGenerator