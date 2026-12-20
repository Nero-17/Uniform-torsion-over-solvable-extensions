import MultSaturation
import MultPower

namespace Q473Plus.Effect.Payload.HilbertSingle

theorem saturation_finite_power_test {R A : Type} [CommRing R] [CommRing A]
    [IsNoetherianRing A] (f : R →+* A) (I : Ideal A) (l : List R) :
    ∃ n : ℕ, ∀ x : A,
      (∃ m : ℕ, ∀ y ∈ (Ideal.span {z | z ∈ l.map f}) ^ m, y * x ∈ I) ↔
      ∀ y ∈ (MultPower.generators l n).map f, y * x ∈ I := by
  obtain ⟨n,h⟩ := saturation_stops I (Ideal.span {z | z ∈ l.map f})
  refine ⟨n,fun x => ?_⟩
  rw [← satStep_iff I _ n h x]
  change (∀ y ∈ (Ideal.span {z | z ∈ l.map f}) ^ n, y * x ∈ I) ↔ _
  rw [← MultPower.span_map_generators f l n]
  constructor
  · exact fun hh y hy => hh y (Ideal.subset_span hy)
  · intro hh y hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact hh z hz
    | zero => simp
    | add a b _ _ ha hb =>
      rw [add_mul]
      exact I.add_mem ha hb
    | smul c a _ ha =>
      rw [smul_eq_mul, mul_assoc]
      exact I.mul_mem_left c ha

#print axioms saturation_finite_power_test
end Q473Plus.Effect.Payload.HilbertSingle
