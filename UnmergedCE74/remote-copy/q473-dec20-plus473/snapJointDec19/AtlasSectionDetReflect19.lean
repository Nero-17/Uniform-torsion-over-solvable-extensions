import AtlasSectionRatioJoin19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
theorem det_ratio_of_mul_eq_one19
    {R F I : Type*} [CommRing R] [Field F] [Fintype I] [DecidableEq I]
    (φ : R →+* F) (A B : Matrix I I R) (hAB : A * B = 1)
    (s t : F) (hs : s ≠ 0) (ht : t = s * (A.map φ).det) :
    t / s = φ A.det ∧ t ≠ 0 ∧ s / t = φ B.det := by
  have hab : φ A.det * φ B.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, hAB, Matrix.det_one, map_one]
  have ha : φ A.det ≠ 0 := left_ne_zero_of_mul_eq_one hab
  have ht' : t = s * φ A.det := by
    rw [ht, RingHom.map_det]
    rfl
  have htn : t ≠ 0 := by rw [ht']; exact mul_ne_zero hs ha
  refine ⟨(div_eq_iff hs).mpr ?_, htn, (div_eq_iff htn).mpr ?_⟩
  · rw [ht', mul_comm]
  · rw [ht', mul_comm (φ B.det), mul_assoc, hab, mul_one]

theorem section_cross_reflect19
    {R F : Type} [CommRing R] [Field F]
    (φ : R →+* F) (hφ : Function.Injective φ)
    (a b h g t w : R) (e : ℕ)
    (heq : φ a * φ h * φ t ^ e = φ b * φ g * φ w ^ e) :
    a * h * t ^ e = b * g * w ^ e := by
  apply hφ
  simpa only [map_mul, map_pow] using heq

theorem regular_coefficient_unique19
    {R F : Type} [CommRing R] [Field F]
    (φ : R →+* F) (hφ : Function.Injective φ)
    (a b h g t w : R) (e : ℕ)
    (heq : φ a * φ h * φ t ^ e = φ b * φ g * φ w ^ e)
    (hh : IsUnit h) (ht : IsUnit t) :
    ∃! a' : R, a' * h * t ^ e = b * g * w ^ e := by
  have ha := section_cross_reflect19 φ hφ a b h g t w e heq
  refine ⟨a,ha,?_⟩
  intro a' he
  apply hφ
  have hm := congrArg φ (he.trans ha.symm)
  simp only [map_mul,map_pow] at hm
  exact mul_right_cancel₀ (hh.map φ).ne_zero
    (mul_right_cancel₀ (pow_ne_zero e (ht.map φ).ne_zero) hm)
#print axioms det_ratio_of_mul_eq_one19
#print axioms regular_coefficient_unique19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
