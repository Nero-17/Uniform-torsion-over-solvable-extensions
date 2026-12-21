import ChartGenerators

namespace Cartier473

theorem finite07 {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (J K H : Ideal A) (n : ℕ)
    (s t : Finset A)
    (hs : Ideal.span (↑s : Set A) = K ^ n)
    (ht : Ideal.span (↑t : Set A) = H)
    (forward : ∀ a ∈ s, a ∈ H ⊔ J)
    (backward : ∀ b ∈ t, b ∈ K ^ n ⊔ J) :
    ∃ u v : Finset B, Ideal.span (↑u : Set B) = (Ideal.map f K) ^ n ∧
      Ideal.span (↑v : Set B) = Ideal.map f H ∧
      (∀ a ∈ u, a ∈ Ideal.map f H ⊔ Ideal.map f J) ∧
      (∀ b ∈ v, b ∈ (Ideal.map f K) ^ n ⊔ Ideal.map f J) := by
  classical
  have hu : Ideal.span (↑(s.image f) : Set B) = (Ideal.map f K) ^ n := by
    rw [Finset.coe_image, ← Ideal.map_span, hs, Ideal.map_pow]
  have hv : Ideal.span (↑(t.image f) : Set B) = Ideal.map f H := by
    rw [Finset.coe_image, ← Ideal.map_span, ht]
  refine ⟨s.image f, t.image f, hu, hv, ?_⟩
  apply (chart_power_sup_iff_generators (Ideal.map f J) (Ideal.map f K)
    (Ideal.map f H) n (s.image f) (t.image f) hu hv).mp
  have e := (chart_power_sup_iff_generators J K H n s t hs ht).mpr
    ⟨forward, backward⟩
  simpa only [Ideal.map_sup, Ideal.map_pow] using congrArg (Ideal.map f) e

end Cartier473
