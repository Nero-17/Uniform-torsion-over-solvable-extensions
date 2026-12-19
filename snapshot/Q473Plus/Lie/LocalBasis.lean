import Q473Plus.Lie.WeightIntegral
namespace Q473Plus.Lie
theorem local_basis {p : ℕ} [Fact p.Prime] (L : Type) [Field L] [Algebra ℚ_[p] L]
    [FiniteDimensional ℚ_[p] L] [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]
    (val : ∀ x : L, IsIntegral ℤ_[p] x ∨ IsIntegral ℤ_[p] x⁻¹) :
    Nonempty (LocalIntegers p L) := by
  let V := integralClosure ℤ_[p] L
  let : Module.IsTorsionFree ℤ_[p] L :=
    Module.IsTorsionFree.trans_faithfulSMul ℤ_[p] ℚ_[p] L
  let : Module.Finite ℤ_[p] V := IsIntegralClosure.finite ℤ_[p] ℚ_[p] L V
  let : Module.Free ℤ_[p] V := IsIntegralClosure.module_free ℤ_[p] ℚ_[p] L V
  let : IsFractionRing V L := IsIntegralClosure.isFractionRing_of_finite_extension ℤ_[p] ℚ_[p] L V
  have rank : Module.finrank ℤ_[p] V = Module.finrank ℚ_[p] L :=
    IsIntegralClosure.rank ℤ_[p] ℚ_[p] L V
  let : PreValuationRing V := by
    constructor
    intro a b
    by_cases ha : a.val = 0
    · exact ⟨0,Or.inr (Subtype.ext (by change b.val * 0 = a.val; rw [ha,mul_zero]))⟩
    by_cases hb : b.val = 0
    · exact ⟨0,Or.inl (Subtype.ext (by change a.val * 0 = b.val; rw [hb,mul_zero]))⟩
    rcases val (b.val / a.val) with h | h
    · exact ⟨⟨_,h⟩,Or.inl (Subtype.ext (show a.val * (b.val / a.val) = b.val by field_simp))⟩
    · exact ⟨⟨_,h⟩,Or.inr (Subtype.ext (show b.val * (b.val / a.val)⁻¹ = a.val by field_simp))⟩
  let : ValuationRing V := ValuationRing.mk
  exact ⟨{ V := V
           compat := fun z => by
             rw [← IsScalarTower.algebraMap_apply ℤ_[p] V L,← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] L]
           basis := (Module.finBasis ℤ_[p] V).reindex (finCongr rank) }⟩
end Q473Plus.Lie
