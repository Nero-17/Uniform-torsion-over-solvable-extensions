import MultGrowth

namespace Q473Plus.Effect.Payload.HilbertSingle

variable {A : Type} [CommRing A] (I J : Ideal A)

def satStep (n : ℕ) : Ideal A where
  carrier := {x | ∀ y ∈ J ^ n, y * x ∈ I}
  zero_mem' := by
    intro y _
    rw [mul_zero]
    exact I.zero_mem
  add_mem' := by
    intro x z hx hz y hy
    rw [mul_add]
    exact I.add_mem (hx y hy) (hz y hy)
  smul_mem' := by
    intro a x hx y hy
    change y * (a * x) ∈ I
    rw [mul_left_comm]
    exact I.mul_mem_left a (hx y hy)

theorem satStep_succ (n : ℕ) (x : A) :
    x ∈ satStep I J (n+1) ↔ ∀ z ∈ J, z * x ∈ satStep I J n := by
  change (∀ y ∈ J ^ (n+1), y * x ∈ I) ↔ _
  rw [pow_succ]
  constructor
  · intro h z hz y hy
    rw [← mul_assoc]
    exact h _ (Ideal.mul_mem_mul hy hz)
  · intro h
    have sub : J ^ n * J ≤ satStep I (Ideal.span {x}) 1 := by
      refine Ideal.mul_le.mpr ?_
      intro y hy z hz a ha
      rw [pow_one, Ideal.mem_span_singleton] at ha
      obtain ⟨b,rfl⟩ := ha
      convert I.mul_mem_left b (show y * (z * x) ∈ I from h z hz y hy) using 1
      ring
    intro y hy
    have e : x * y ∈ I := sub hy x (by
      rw [pow_one]
      exact Ideal.subset_span (Set.mem_singleton x))
    rwa [mul_comm]

theorem satStep_mono : Monotone (satStep I J) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  exact (satStep_succ I J n x).mpr fun z _ => (satStep I J n).mul_mem_left z hx

theorem saturation_stops [IsNoetherianRing A] :
    ∃ n, satStep I J (n+1) ≤ satStep I J n :=
  ideal_chain_stall _ (satStep_mono I J)

theorem satStep_iff (n : ℕ) (h : satStep I J (n+1) ≤ satStep I J n) (x : A) :
    x ∈ satStep I J n ↔ ∃ m : ℕ, ∀ y ∈ J ^ m, y * x ∈ I := by
  have bound (m : ℕ) : satStep I J m ≤ satStep I J n := by
    induction m with
    | zero => exact satStep_mono I J (Nat.zero_le n)
    | succ m ih =>
      intro a ha
      apply h
      exact (satStep_succ I J n a).mpr fun z hz =>
        ih ((satStep_succ I J m a).mp ha z hz)
  exact ⟨fun hx => ⟨n,hx⟩, fun ⟨m,hm⟩ => bound m hm⟩

end Q473Plus.Effect.Payload.HilbertSingle
