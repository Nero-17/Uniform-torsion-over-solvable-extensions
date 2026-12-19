import Mathlib

namespace Q473.Division

variable {R D : Type*} [Ring R] [Ring D] [Algebra ℚ D]

/-- Every element of the rational span of an integral endomorphism ring
has a nonzero integral multiple in the ring. -/
theorem clear_geometric_denominators (ι : R →+* D)
    (hspan : Submodule.span ℚ (Set.range ι) = ⊤) (e : D) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ f : R, ι f = (m : ℚ) • e := by
  have he : e ∈ Submodule.span ℚ (Set.range ι) := by rw [hspan]; exact Submodule.mem_top
  refine Submodule.span_induction
    (p := fun x _ => ∃ m : ℤ, m ≠ 0 ∧ ∃ f : R, ι f = (m : ℚ) • x) ?_ ?_ ?_ ?_ he
  · rintro _ ⟨f, rfl⟩
    exact ⟨1, one_ne_zero, f, by simp⟩
  · exact ⟨1, one_ne_zero, 0, by simp⟩
  · rintro x y _ _ ⟨m, hm, f, hf⟩ ⟨n, hn, g, hg⟩
    refine ⟨m * n, mul_ne_zero hm hn, n • f + m • g, ?_⟩
    rw [map_add, map_zsmul, map_zsmul, hf, hg, ← Int.cast_smul_eq_zsmul ℚ,
      ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul, Int.cast_mul, smul_add,
      mul_comm (n : ℚ) (m : ℚ)]
  · rintro q x _ ⟨m, hm, f, hf⟩
    have hden : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hq : (q.num : ℚ) = q * q.den :=
      (div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den : ℚ) ≠ 0)).mp (Rat.num_div_den q)
    refine ⟨m * q.den, mul_ne_zero hm hden, q.num • f, ?_⟩
    rw [map_zsmul, hf, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul, Int.cast_mul,
      Int.cast_natCast, hq]
    congr 1
    ring

/-- Apply this with the geometric endomorphism ring, its rationalization,
and the conjugation actions. The right ideal is unchanged by clearing denominators. -/
theorem exists_fixed_integral_endomorphism {G : Type*} [Group G]
    [MulSemiringAction G R] [MulSemiringAction G D] [SMulCommClass G ℚ D]
    (ι : R →+* D) (hinj : Function.Injective ι)
    (hspan : Submodule.span ℚ (Set.range ι) = ⊤)
    (H : Subgroup G) (hι : ∀ g ∈ H, ∀ f : R, ι (g • f) = g • ι f)
    (e : D) (he : e * e = e) (hne : e ≠ 0) (hfix : ∀ g ∈ H, g • e = e) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ f : R, f ≠ 0 ∧ ι f = (m : ℚ) • e ∧
      (∀ g ∈ H, g • f = f) ∧ f * f = m • f ∧
      Set.range (fun x : D => ι f * x) = Set.range (fun x : D => e * x) := by
  obtain ⟨m, hm, f, hf⟩ := clear_geometric_denominators ι hspan e
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  refine ⟨m, hm, f, ?_, hf, ?_, ?_, ?_⟩
  · intro hz
    exact (smul_ne_zero hm' hne) (hf.symm.trans (by rw [hz, map_zero]))
  · intro g hg
    apply hinj
    rw [hι g hg, hf, smul_comm g (m : ℚ) e, hfix g hg]
  · apply hinj
    rw [map_mul, map_zsmul, hf, smul_mul_assoc, mul_smul_comm, he,
      Int.cast_smul_eq_zsmul ℚ]
  · apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨(m : ℚ) • x, ?_⟩
      change e * ((m : ℚ) • x) = ι f * x
      rw [hf, smul_mul_assoc, mul_smul_comm]
    · rintro _ ⟨x, rfl⟩
      refine ⟨(m : ℚ)⁻¹ • x, ?_⟩
      change ι f * ((m : ℚ)⁻¹ • x) = e * x
      rw [hf, smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ hm']

end Q473.Division
