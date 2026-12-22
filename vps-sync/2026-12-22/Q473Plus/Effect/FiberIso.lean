import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
namespace Q473Plus.Effect.RankTables
open scoped TensorProduct
theorem fiber_bijective (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [IsReduced A]
    (h : ∀ p : PrimeSpectrum A, Function.Bijective
      (algebraMap p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] B))) :
    Function.Bijective (algebraMap A B) := by
  constructor
  · rw [RingHom.injective_iff_ker_eq_bot]
    apply bot_unique
    rw [← Ideal.zero_eq_bot, ← nilradical_eq_zero A, PrimeSpectrum.nilradical_eq_iInf]
    apply le_iInf
    intro p a ha
    rw [← p.asIdeal.ker_algebraMap_residueField, RingHom.mem_ker]
    apply (h p).1
    rw [map_zero]
    change (algebraMap A p.asIdeal.ResidueField a) ⊗ₜ[A] (1 : B) = 0
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one, RingHom.mem_ker.mp ha, TensorProduct.tmul_zero]
  · let D := LinearMap.range (Algebra.linearMap A B)
    have one : D.mkQ 1 = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨1,map_one (algebraMap A B)⟩
    have hs : Subsingleton (B ⧸ D) := by
      apply (Module.support_eq_empty_iff (R := A)).mp
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hnt := (Module.mem_support_iff_nontrivial_residueField_tensorProduct
        (M := B ⧸ D) p).mp hp
      obtain ⟨w,hw⟩ := exists_ne (0 : p.asIdeal.ResidueField ⊗[A] (B ⧸ D))
      obtain ⟨z,rfl⟩ := LinearMap.lTensor_surjective p.asIdeal.ResidueField D.mkQ_surjective w
      obtain ⟨a,rfl⟩ := (h p).2 z
      apply hw
      change a ⊗ₜ[A] D.mkQ 1 = 0
      rw [one,TensorProduct.tmul_zero]
    intro b
    exact (Submodule.Quotient.mk_eq_zero D).mp (Subsingleton.elim (Submodule.Quotient.mk b) 0)
end Q473Plus.Effect.RankTables
