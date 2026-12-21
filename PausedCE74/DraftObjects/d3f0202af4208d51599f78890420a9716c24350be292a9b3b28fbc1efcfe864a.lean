import MarkedLift2548
namespace Q473.Kummer473
theorem markedGraded2548 {R : Type*} [CommRing R] (I : Ideal R) (E : R)
    (he : E * (1 - E) ∈ I) (n : ℕ) :
    let J := I ⊔ Ideal.span {1 - E}
    ∃ h : I ^ n * J ≤ J ^ (n + 1),
      Set.BijOn (Ideal.Quotient.factor h)
        ((Ideal.Quotient.mk (I ^ n * J)) '' (↑(I ^ n) : Set R))
        ((Ideal.Quotient.mk (J ^ (n + 1))) '' (↑(J ^ n) : Set R)) := by
  intro J
  have inc : I ^ n ≤ J ^ n := pow_le_pow_left₀ (show I ≤ J from le_sup_left) bot_le n
  have hle : I ^ n * J ≤ J ^ (n + 1) := by
    rw [pow_succ]
    exact mul_le_mul' inc le_rfl
  have hφ (a : R) : Ideal.Quotient.factor hle (Ideal.Quotient.mk (I ^ n * J) a) =
      Ideal.Quotient.mk (J ^ (n + 1)) a := rfl
  obtain ⟨rep, ker⟩ := markedLift2548 I E he n
  refine ⟨hle, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, inc ha, (hφ a).symm⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [hφ, hφ] at hab
    exact Ideal.Quotient.eq.mpr ((ker (a - b) ((I ^ n).sub_mem ha hb)).mp
      (Ideal.Quotient.eq.mp hab))
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := rep a ha
    refine ⟨Ideal.Quotient.mk (I ^ n * J) b, ⟨b, hb, rfl⟩, ?_⟩
    rw [hφ]
    exact (Ideal.Quotient.eq.mpr hab).symm
end Q473.Kummer473
