import Mathlib
namespace Q473Plus.Dominance
open scoped TensorProduct nonZeroDivisors
variable {R S C L : Type} [CommRing R] [CommRing S] [Algebra R S]
  [Field C] [Algebra R C] [IsFractionRing R C] [Field L]
  [Algebra R L] [Algebra C L] [IsScalarTower R C L]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem tensor_fraction_injective (f : S →ₐ[R] L) (inj : Function.Injective f) :
    ∃ g : S ⊗[R] C →ₐ[C] L, Function.Injective g ∧
      ∀ (s : S) (c : C), g (s ⊗ₜ[R] c) = f s * algebraMap C L c := by
  let φ := AlgHom.liftEquiv R C S L f
  let ψ := φ.toRingHom.comp (Algebra.TensorProduct.comm R S C).toRingEquiv.toRingHom
  let g : S ⊗[R] C →ₐ[C] L := ⟨ψ,by
    intro c
    change φ (Algebra.TensorProduct.comm R S C (1 ⊗ₜ[R] c)) = _
    simp [φ,Algebra.smul_def]⟩
  have val (s : S) (c : C) : g (s ⊗ₜ[R] c) = f s * algebraMap C L c := by
    change φ (Algebra.TensorProduct.comm R S C (s ⊗ₜ[R] c)) = _
    simp [φ,Algebra.smul_def,mul_comm]
  refine ⟨g,?_,val⟩
  apply (injective_iff_map_eq_zero g).mpr
  intro x hx
  let M := Algebra.algebraMapSubmonoid S R⁰
  obtain ⟨⟨s,t⟩,ht⟩ := IsLocalization.surj M x
  have hs := congrArg g ht
  change g (x * _) = g (s ⊗ₜ[R] (1 : C)) at hs
  rw [map_mul,hx,zero_mul,val,map_one,mul_one] at hs
  have hz : s = 0 := inj (hs.symm.trans (map_zero _).symm)
  rw [hz,map_zero] at ht
  exact (IsLocalization.map_units (S ⊗[R] C) t).mul_left_inj.mp (ht.trans (zero_mul _).symm)

#print axioms tensor_fraction_injective
end Q473Plus.Dominance
