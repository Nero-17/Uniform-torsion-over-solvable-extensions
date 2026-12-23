import Mathlib

namespace Q473.S07.GalDesc

open IntermediateField
open scoped Topology

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [halg : IsAlgClosure K Ω]
include halg

private theorem finiteGaloisInside (U : Set (Ω ≃ₐ[K] Ω)) (hu : U ∈ 𝓝 1) :
    ∃ D : IntermediateField K Ω, FiniteDimensional K D ∧ IsGalois K D ∧
      (D.fixingSubgroup : Set (Ω ≃ₐ[K] Ω)) ⊆ U := by
  obtain ⟨E, hfin, hn, hU⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K Ω U).mp hu
  let D := E ⊓ separableClosure K Ω
  have hd : D ≤ E := inf_le_left
  have hf : FiniteDimensional K D :=
    FiniteDimensional.of_injective (inclusion hd).toLinearMap (inclusion hd).injective
  have hs : Algebra.IsSeparable K D :=
    (le_separableClosure_iff K Ω D).mp inf_le_right
  have hnormal : Normal K D := by unfold D; infer_instance
  refine ⟨D, hf, isGalois_iff.mpr ⟨hs, hnormal⟩, ?_⟩
  intro σ hσ
  apply hU
  exact (IntermediateField.mem_fixingSubgroup_iff E σ).mpr (by
      intro x hx
      let q := ringExpChar (separableClosure K Ω)
      obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure K Ω) q x
      have hsep : x ^ q ^ n ∈ separableClosure K Ω := by
        rw [← hy]
        exact y.property
      have hE : x ^ q ^ n ∈ E := by
        simpa only [zpow_natCast] using E.pow_mem hx ((q ^ n : ℕ) : ℤ)
      have hm : x ^ q ^ n ∈ D := by
        change x ^ q ^ n ∈ E ∧ x ^ q ^ n ∈ separableClosure K Ω
        exact ⟨hE, hsep⟩
      have he := (IntermediateField.mem_fixingSubgroup_iff D σ).mp hσ _ hm
      rw [map_pow] at he
      haveI := expChar_of_injective_ringHom (algebraMap (separableClosure K Ω) Ω).injective q
      exact iterateFrobenius_inj Ω q n he)

theorem descend {G : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (ρ : (Ω ≃ₐ[K] Ω) →* G) (hc : Continuous ρ) :
    ∃ (D : IntermediateField K Ω) (_fin : FiniteDimensional K D) (_gal : IsGalois K D)
      (q : (D ≃ₐ[K] D) →* ρ.range), Function.Surjective q ∧
      (∀ σ : Ω ≃ₐ[K] Ω, q (AlgEquiv.restrictNormalHom D σ) = ρ.rangeRestrict σ) ∧
      (∀ (H : Subgroup ρ.range) (σ : Ω ≃ₐ[K] Ω),
        (∀ x : D, x ∈ fixedField (H.comap q) → σ (x : Ω) = (x : Ω)) ↔
          ρ.rangeRestrict σ ∈ H) := by
  have hu : ρ ⁻¹' ({1} : Set G) ∈ 𝓝 1 :=
    ((isOpen_discrete _).preimage hc).mem_nhds (by simp)
  obtain ⟨D, hf, hg, hd⟩ := finiteGaloisInside _ hu
  let r : (Ω ≃ₐ[K] Ω) →* (D ≃ₐ[K] D) := AlgEquiv.restrictNormalHom D
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective Ω
  have hk : r.ker ≤ ρ.rangeRestrict.ker := by
    change (AlgEquiv.restrictNormalHom D (F := K) (K₁ := Ω)).ker ≤ _
    rw [D.restrictNormalHom_ker]
    intro σ hσ
    exact MonoidHom.mem_ker.mpr (Subtype.ext (show ρ σ = 1 from hd hσ))
  let f : {g : (Ω ≃ₐ[K] Ω) →* ρ.range // r.ker ≤ g.ker} := ⟨ρ.rangeRestrict, hk⟩
  let q := r.liftOfSurjective hr f
  have hq (σ : Ω ≃ₐ[K] Ω) : q (r σ) = ρ.rangeRestrict σ :=
    r.liftOfRightInverse_comp_apply (Function.surjInv hr)
      (Function.rightInverse_surjInv hr) f σ
  refine ⟨D, hf, hg, q, ?_, hq, ?_⟩
  · intro y
    obtain ⟨σ, rfl⟩ := ρ.rangeRestrict_surjective y
    exact ⟨r σ, hq σ⟩
  · intro H σ
    rw [← hq σ]
    change _ ↔ r σ ∈ H.comap q
    have e := IntermediateField.mem_fixingSubgroup_iff (fixedField (H.comap q)) (r σ)
    rw [fixingSubgroup_fixedField] at e
    rw [e]
    apply forall_congr'
    intro x
    apply forall_congr'
    intro _
    rw [Subtype.ext_iff]
    change _ ↔ (↑(AlgEquiv.restrictNormalHom D σ x) : Ω) = (x : Ω)
    rw [AlgEquiv.restrictNormalHom_apply]

end Q473.S07.GalDesc
