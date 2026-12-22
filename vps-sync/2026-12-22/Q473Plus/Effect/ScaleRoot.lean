import Mathlib.RingTheory.Algebraic.Integral
namespace Q473Plus.Effect.RelativeConstants
theorem scale_root {A S K L : Type} [CommRing A] [IsDomain A] [CommRing S] [IsDomain S]
    [Field K] [Field L] [Algebra A S] [Module.Finite A S] [Algebra A K] [IsFractionRing A K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L]
    (comm : (algebraMap S L).comp (algebraMap A S) = (algebraMap K L).comp (algebraMap A K))
    (z : L) : ∃ (a : A) (s : S), a ≠ 0 ∧
      algebraMap S L s = algebraMap K L (algebraMap A K a) * z := by
  have inj : Function.Injective (algebraMap A S) := by
    intro x y e
    apply IsFractionRing.injective A K
    apply (algebraMap K L).injective
    change ((algebraMap K L).comp (algebraMap A K)) x = ((algebraMap K L).comp (algebraMap A K)) y
    rw [← comm, RingHom.comp_apply, RingHom.comp_apply, e]
  have fs : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).mpr inj
  obtain ⟨⟨s,⟨b,hb⟩⟩,e⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid S (nonZeroDivisors A)) z
  obtain ⟨a,ha,rfl⟩ := hb
  refine ⟨a,s,nonZeroDivisors.ne_zero ha,?_⟩
  change z * algebraMap S L (algebraMap A S a) = algebraMap S L s at e
  rw [← e,mul_comm z,show algebraMap S L (algebraMap A S a) = _ from DFunLike.congr_fun comm a]
  rfl
#print axioms scale_root
end Q473Plus.Effect.RelativeConstants
