import Q473Plus.Effect.ScaleRoot
import Mathlib
namespace Q473Plus.Effect.RelativeConstants
open IntermediateField
variable {A S K L : Type} [CommRing A] [IsDomain A] [CommRing S] [IsDomain S]
    [Field K] [Field L] [Algebra A S] [Module.Finite A S] [Algebra A K] [IsFractionRing A K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L]
theorem scale_primitive
    (comm : (algebraMap S L).comp (algebraMap A S) = (algebraMap K L).comp (algebraMap A K))
    (z : L) (hz : K⟮z⟯ = ⊤) :
    ∃ s : S, K⟮algebraMap S L s⟯ = ⊤ := by
  obtain ⟨a,s,ha,eq⟩ := scale_root comm z
  have h : algebraMap K L (algebraMap A K a) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha)
  refine ⟨s,top_unique ?_⟩
  rw [← hz]
  apply IntermediateField.adjoin_le_iff.mpr
  rw [Set.singleton_subset_iff]
  have hs : algebraMap S L s ∈ K⟮algebraMap S L s⟯ := mem_adjoin_simple_self _ _
  have ht := (K⟮algebraMap S L s⟯).div_mem hs
    ((K⟮algebraMap S L s⟯).algebraMap_mem (algebraMap A K a))
  rw [eq,mul_div_cancel_left₀ _ h,← eq] at ht
  exact ht
#print axioms scale_primitive
end Q473Plus.Effect.RelativeConstants
