import TowerOrbitExactVolume
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000
theorem tower_range_sequence {W Z : Type} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z] (f : W →ₗ[ℂ] Z) :
    ∃ i : LinearMap.ker f →ₗ[ℂ] W, ∃ p : W →ₗ[ℂ] LinearMap.range f,
      Function.Injective i ∧ Function.Surjective p ∧ LinearMap.range i = LinearMap.ker p := by
  refine ⟨(LinearMap.ker f).subtype, f.rangeRestrict, Subtype.val_injective, ?_, ?_⟩
  · rintro ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp y.property))
    · intro hx
      have hz : f x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      exact ⟨⟨x, LinearMap.mem_ker.mpr hz⟩, rfl⟩

namespace LocalCoefficients
variable {K P W : Type} [Field K] [Algebra ℂ K] [AddCommGroup P] [Module ℂ P]
  [AddCommGroup W] [Module ℂ W] (D : LocalCoefficients ℂ K P)

noncomputable def hyperplaneImageMap (B : W →ₗ[ℂ] MvPolynomial (Fin D.r) ℂ) :=
  (Ideal.Quotient.mkₐ ℂ (Ideal.span
    {(MvPolynomial.X D.o : MvPolynomial (Fin D.r) ℂ)})).toLinearMap.comp B

theorem image_realization (B : W →ₗ[ℂ] MvPolynomial (Fin D.r) ℂ)
    (lift : P →ₗ[ℂ] W)
    (coeff : ∀ i j, D.x i ≠ 0 → D.v i j ≠ 0 → ∀ z,
      ∃ c, D.a i j z = D.ratioEval i j (B (lift z)) * c) :
    Nonempty (RestrictionRealization D (LinearMap.range (D.hyperplaneImageMap B))) := by
  refine ⟨⟨B.comp lift, LinearMap.range (D.hyperplaneImageMap B), LinearEquiv.refl ℂ _,
    fun z => ⟨lift z, rfl⟩, coeff⟩⟩
end LocalCoefficients
end Q473Plus.Cad

