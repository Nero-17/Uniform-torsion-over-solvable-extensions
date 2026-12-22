import Mathlib
namespace Q473Plus.Effect
open scoped TensorProduct nonZeroDivisors

theorem generic_coordinates {A K S ι : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [CommRing S] [Algebra A S]
    [Finite ι] (z : ι → S ⊗[A] K) :
    ∃ a : A, a ≠ 0 ∧ ∃ y : ι → S, ∀ i, algebraMap S (S ⊗[A] K) (y i) = a • z i := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Algebra.algebraMapSubmonoid S A⁰) z
  obtain ⟨a,ha,e⟩ := b.property
  choose y hy using hb
  refine ⟨a,mem_nonZeroDivisors_iff_ne_zero.mp ha,y,fun i => ?_⟩
  exact (hy i).trans (by rw [← e, algebraMap_smul])

theorem spread_integral_generators {A B S T L ι : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] [CommRing S] [Algebra B S] [Algebra A S]
    [IsScalarTower A B S] [CommRing T] [Algebra B T] [Algebra S T] [IsScalarTower B S T]
    [CommRing L] [Algebra B L] [Algebra L T] [IsScalarTower B L T]
    [IsLocalization (Algebra.algebraMapSubmonoid B A⁰) L]
    [IsLocalization (Algebra.algebraMapSubmonoid S (Algebra.algebraMapSubmonoid B A⁰)) T]
    [Fintype ι] (x : ι → S) (hx : ∀ i, IsIntegral L (algebraMap S T (x i))) :
    ∃ a : A, a ≠ 0 ∧ ∀ i, IsIntegral B (a • x i) := by
  classical
  let M := Algebra.algebraMapSubmonoid B A⁰
  have single (i : ι) : ∃ b : M, IsIntegral B ((b : B) • x i) := by
    obtain ⟨b,hb⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M _ (hx i)
    have h : IsIntegral B (algebraMap S T ((b : B) • x i)) := by
      rw [Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply B S T,← Algebra.smul_def]
      exact hb
    obtain ⟨c,hc,hint⟩ := IsLocalization.exists_isIntegral_smul_of_isIntegral_map M h
    exact ⟨⟨c * b, M.mul_mem hc b.property⟩, by simpa only [mul_smul] using hint⟩
  choose b hb using single
  obtain ⟨a,ha,e⟩ := (∏ i, b i).property
  refine ⟨a,mem_nonZeroDivisors_iff_ne_zero.mp ha,fun i => ?_⟩
  rw [← algebraMap_smul B a, e]
  obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
  rw [hc,mul_comm,Submonoid.coe_mul,mul_smul]
  exact (hb i).smul (c : B)
#print axioms spread_integral_generators
end Q473Plus.Effect
