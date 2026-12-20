import Mathlib

namespace Q473Plus.Cad

/-- Project the specialised block stabiliser onto the open generic image.
The domain of the projection is the generic block stabiliser. -/
theorem cad_specialised_block_open
    {G Γ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [T2Space Γ] (B H : Subgroup G) (hB : IsClosed (B : Set G))
    [H.FiniteIndex] (hH : IsClosed (H : Set G))
    (P : Subgroup Γ) (hP : IsOpen (P : Set Γ))
    (π : B →* P) (hc : Continuous π) (hs : Function.Surjective π)
    (X : Subgroup Γ) (hx : ∀ p : P, p.val ∈ X ↔ ∃ b : B, b.val ∈ H ∧ π b = p)
    (hle : X ≤ P) : IsOpen (X : Set Γ) := by
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  have ho : IsOpen (H : Set G) := H.isOpen_of_isClosed_of_finiteIndex hH
  have hpull : IsOpen (π ⁻¹' {p : P | p.val ∈ X}) := by
    apply isOpen_iff_forall_mem_open.mpr
    intro b hb
    obtain ⟨a, ha, hab⟩ := (hx (π b)).mp hb
    refine ⟨{c : B | (a * b⁻¹ * c).val ∈ H}, ?_, ?_, ?_⟩
    · intro c h
      apply (hx (π c)).mpr
      exact ⟨a * b⁻¹ * c, h, by simp [hab]⟩
    · exact ho.preimage (show Continuous (fun c : B => (a * b⁻¹ * c).val) from
        continuous_subtype_val.comp (continuous_const.mul continuous_id))
    · change (a * b⁻¹ * b).val ∈ H
      rw [mul_assoc, inv_mul_cancel, mul_one]
      exact ha
  have hu : IsOpen {p : P | p.val ∈ X} := by
    have hclosed := hc.isClosedMap _ hpull.isClosed_compl
    rw [← Set.preimage_compl, Set.image_preimage_eq _ hs] at hclosed
    exact isClosed_compl_iff.mp hclosed
  have he : Subtype.val '' {p : P | p.val ∈ X} = (X : Set Γ) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro h
      exact ⟨⟨x, hle h⟩, h, rfl⟩
  rw [← he]
  exact hP.isOpenMap_subtype_val _ hu

end Q473Plus.Cad
