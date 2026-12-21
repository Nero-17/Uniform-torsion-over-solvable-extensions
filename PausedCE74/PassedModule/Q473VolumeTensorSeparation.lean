import Mathlib

namespace Q473Plus.Cad

theorem volume_reduced_complex_separation
    {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A] [IsReduced A]
    (x : A) (vanish : ∀ p : A →ₐ[ℂ] ℂ, p x = 0) : x = 0 := by
  have nil : IsNilpotent x := by
    apply nilpotent_iff_mem_prime.mpr
    intro J hJ
    letI : J.IsPrime := hJ
    letI : IsArtinianRing A := isArtinian_of_tower ℂ inferInstance
    letI : J.IsMaximal := (IsArtinianRing.isPrime_iff_isMaximal J).mp hJ
    letI : Field (A ⧸ J) := Ideal.Quotient.field J
    let p : (A ⧸ J) →ₐ[ℂ] ℂ := IsAlgClosed.lift
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply p.injective
    rw [map_zero]
    exact vanish (p.comp (Ideal.Quotient.mkₐ ℂ J))
  exact IsReduced.eq_zero x nil

theorem volume_tensor_separation
    {R M I : Type} [CommRing R] [Algebra R ℂ] [CommRing M] [Algebra R M]
    [Fintype I] [IsReduced (TensorProduct R ℂ M)]
    (basis : Module.Basis I R M) (x : TensorProduct R ℂ M)
    (vanish : ∀ p : TensorProduct R ℂ M →ₐ[ℂ] ℂ, p x = 0) : x = 0 := by
  letI : FiniteDimensional ℂ (TensorProduct R ℂ M) :=
    Module.Finite.of_basis (Module.Basis.baseChange ℂ basis)
  exact volume_reduced_complex_separation x vanish

#print axioms volume_tensor_separation
end Q473Plus.Cad
