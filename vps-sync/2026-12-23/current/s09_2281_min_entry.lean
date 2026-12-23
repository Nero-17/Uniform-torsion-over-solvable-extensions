import Mathlib

namespace Q473.CE74

theorem min_entry_dvd_delta
    {R I J : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [Finite I] [Finite J] (X : Matrix I J R) {δ : R} (_hδ : δ ≠ 0)
    (h : ∃ i j, ¬ ∃ z ∈ IsLocalRing.maximalIdeal R, X i j = δ * z) :
    ∃ i j, X i j ≠ 0 ∧ (∀ a b, X i j ∣ X a b) ∧ X i j ∣ δ := by
  classical
  obtain ⟨i, j, hij⟩ := h
  let f : I × J → R := fun p => X p.1 p.2
  have aux (s : Finset (I × J)) : ∃ p, ∀ q ∈ s, f p ∣ f q := by
    induction s using Finset.induction_on with
    | empty => exact ⟨(i, j), by simp⟩
    | @insert a s _ ih =>
      obtain ⟨p, hp⟩ := ih
      rcases ValuationRing.dvd_total (f a) (f p) with ha | ha
      · refine ⟨a, fun q hq => ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact dvd_refl _
        · exact dvd_trans ha (hp q hq)
      · refine ⟨p, fun q hq => ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact ha
        · exact hp q hq
  letI := Fintype.ofFinite (I × J)
  obtain ⟨⟨a,b⟩, hp⟩ := aux Finset.univ
  have hd (u : I) (v : J) : X a b ∣ X u v := hp (u,v) (Finset.mem_univ _)
  refine ⟨a, b, ?_, hd, dvd_trans (hd i j) ?_⟩
  · intro he
    have hz := hd i j
    rw [he, zero_dvd_iff] at hz
    exact hij ⟨0, (IsLocalRing.maximalIdeal R).zero_mem, by simpa using hz⟩
  · rcases ValuationRing.dvd_total (X i j) δ with hdiv | ⟨z, hz⟩
    · exact hdiv
    · have hu : IsUnit z := IsLocalRing.notMem_maximalIdeal.mp
        (fun hm => hij ⟨z, hm, hz⟩)
      obtain ⟨u, rfl⟩ := hu
      exact ⟨↑(u⁻¹), by rw [hz, mul_assoc]; simp⟩

end Q473.CE74
