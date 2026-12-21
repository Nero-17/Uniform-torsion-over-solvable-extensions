import KummerMarkedRestriction2548
namespace Q473.Kummer473

theorem markedPrime2548 {R : Type} [CommRing R] [IsDomain R]
    (f : R) (hf : f ≠ 0)
    (e : R ⧸ Ideal.span ({f} : Set R)) (he : e * e = e) :
    ∃ E : R, Ideal.Quotient.mk (Ideal.span {f}) E = e ∧
      ∀ (P : Ideal R) [P.IsPrime],
        ∃ a : Localization.AtPrime P,
          Ideal.map (algebraMap R (Localization.AtPrime P))
            (Ideal.span {f} ⊔ Ideal.span {1 - E}) = Ideal.span {a} ∧
          Function.Injective (fun z => a * z) ∧
          (E ∉ P → a = algebraMap R (Localization.AtPrime P) f) := by
  obtain ⟨E, hE⟩ := Ideal.Quotient.mk_surjective e
  have h : E * (1 - E) ∈ Ideal.span ({f} : Set R) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, map_sub, map_one, hE, mul_sub, mul_one, he, sub_self]
  refine ⟨E, hE, ?_⟩
  intro P inst
  by_cases hp : E ∈ P
  · have hn : 1 - E ∉ P := by
      intro hm
      have hone := P.add_mem hm hp
      rw [sub_add_cancel] at hone
      apply inst.ne_top
      apply top_unique
      intro z _
      simpa only [mul_one] using P.mul_mem_left z hone
    have hu := IsLocalization.map_units (Localization.AtPrime P)
      (⟨1 - E, hn⟩ : P.primeCompl)
    have ho := markedOutside2548 (algebraMap R (Localization.AtPrime P)) f E hu
    refine ⟨1, ?_, ho.2, fun hne => (hne hp).elim⟩
    rw [ho.1, Ideal.span_singleton_one]
  · have hu := IsLocalization.map_units (Localization.AtPrime P)
      (⟨E, hp⟩ : P.primeCompl)
    refine ⟨algebraMap R (Localization.AtPrime P) f,
      markedRestriction2548 _ f E h hu, ?_, fun _ => rfl⟩
    have hn : algebraMap R (Localization.AtPrime P) f ≠ 0 := by
      intro hz
      apply hf
      exact IsLocalization.injective (Localization.AtPrime P)
        P.primeCompl_le_nonZeroDivisors (hz.trans (map_zero _).symm)
    exact fun _ _ hxy => mul_left_cancel₀ hn hxy
end Q473.Kummer473
