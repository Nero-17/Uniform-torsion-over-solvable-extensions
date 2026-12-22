import Q473Plus.Effect.LinearSystemSections
import Q473Plus.Effect.RatioDimension
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Q473Plus.Effect.Atlas
variable {X : Scheme.{0}} [IsIntegral X] (M : X.Modules)
    (e : stalkSpace M (genericPoint X) ≃ₗ[X.functionField] X.functionField)

theorem generic_pluri_ratios (s : Γ(M,⊤)) (hs : genericValue M s ≠ 0) :
    sectionRatios M s = pluriRatios (Set.range (e ∘ genericValue M)) (e (genericValue M s)) := by
  have hn : e (genericValue M s) ≠ 0 := (map_ne_zero_iff e e.injective).mpr hs
  ext z
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨_,⟨w,rfl⟩,?_⟩
    change genericValue M w = z • genericValue M s at hw
    change z = e (genericValue M w) / e (genericValue M s)
    rw [hw,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ hn]
  · rintro ⟨_,⟨w,rfl⟩,hz⟩
    refine ⟨w,?_⟩
    change genericValue M w = z • genericValue M s
    apply e.injective
    rw [map_smul,smul_eq_mul]
    exact ((eq_div_iff hn).mp hz).symm

variable {k : Type} [Field k] (π : X ⟶ Spec (CommRingCat.of k)) {n : ℕ}

theorem full_pluri_ratios (V : X.Opens) [Nonempty V] (hv : genericPoint X ∈ V)
    (g : SheafOfModules.over M V ≅ SheafOfModules.unit _) (hn : 0 < n)
    (h : letI := baseField π;
          Algebra.trdeg k (IntermediateField.adjoin k (allSectionRatios M)) = n) :
    letI := baseField π
    ∃ d ∈ Set.range (e ∘ genericValue M), d ≠ 0 ∧
      Algebra.trdeg k (IntermediateField.adjoin k (pluriRatios
        (Set.range (e ∘ genericValue M)) d)) = n := by
  letI := baseField π
  have ne : (allSectionRatios M).Nonempty := by
    by_contra h'
    rw [Set.not_nonempty_iff_eq_empty.mp h',IntermediateField.adjoin_empty,trdeg_eq_zero] at h
    exact (show (0 : Cardinal) < n by exact_mod_cast hn).ne h
  obtain ⟨_,s,hs,_⟩ := ne
  refine ⟨_,⟨s,rfl⟩,(map_ne_zero_iff e e.injective).mpr hs,?_⟩
  rw [ratio_field M V hv g π s hs,generic_pluri_ratios M e s hs] at h
  exact h
end Q473Plus.Effect.Payload
