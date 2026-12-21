import MarkedIntrinsic2548
namespace Q473.Kummer473

theorem markedLinear2548 {R : Type*} [CommRing R] (I : Ideal R)
    (e : R ⧸ I) (he : e * e = e) (n : ℕ) :
    let J := Ideal.comap (Ideal.Quotient.mk I) (Ideal.span {1 - e})
    let A := Submodule.comap (I ^ n : Ideal R).subtype (I ^ n * J : Ideal R)
    let B := Submodule.comap (J ^ n : Ideal R).subtype (J ^ (n + 1) : Ideal R)
    Nonempty ((↥(I ^ n : Ideal R) ⧸ A) ≃ₗ[R] (↥(J ^ n : Ideal R) ⧸ B)) := by
  intro J A B
  have hIJ : I ≤ J := by
    intro a ha
    change Ideal.Quotient.mk I a ∈ Ideal.span {1 - e}
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact Ideal.zero_mem _
  have inc : I ^ n ≤ J ^ n := pow_le_pow_left₀ bot_le hIJ n
  let g : ↥(I ^ n : Ideal R) →ₗ[R] ↥(J ^ n : Ideal R) := Submodule.inclusion inc
  let f := B.mkQ.comp g
  obtain ⟨rep, ker⟩ := markedIntrinsic2548 I e he n
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨a, rfl⟩ := B.mkQ_surjective y
    obtain ⟨b, hb, hab⟩ := rep a.val a.property
    refine ⟨⟨b, hb⟩, ?_⟩
    change B.mkQ (g ⟨b, hb⟩) = B.mkQ a
    symm
    rw [← sub_eq_zero, ← map_sub]
    change a - g ⟨b, hb⟩ ∈ LinearMap.ker B.mkQ
    rw [Submodule.ker_mkQ]
    exact hab
  have hk : LinearMap.ker f = A := by
    ext a
    change g a ∈ LinearMap.ker B.mkQ ↔ a ∈ A
    rw [Submodule.ker_mkQ]
    exact ker a.val a.property
  rw [← hk]
  exact ⟨f.quotKerEquivOfSurjective hf⟩
end Q473.Kummer473
