import Mathlib.Topology.Constructions
import Mathlib.Tactic.Tauto

namespace Q473.Strata

theorem shrinkOverOpen {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (p : X → B) {U : Set B} {D : Set X} (hU : IsOpen U) (hD : IsOpen D)
    (hop : IsOpenMap (fun x : ↥(p ⁻¹' U) => (⟨p x.val, x.property⟩ : U)))
    (hne : (D ∩ p ⁻¹' U).Nonempty) :
    IsOpen (U ∩ p '' D) ∧ (U ∩ p '' D).Nonempty ∧
    (U ∩ p '' D)ᶜ = Uᶜ ∪ (U ∩ (p '' D)ᶜ) := by
  have hi : IsOpenMap (fun x : ↥(p ⁻¹' U) => p x.val) :=
    hU.isOpenMap_subtypeVal.comp hop
  have he : (fun x : ↥(p ⁻¹' U) => p x.val) '' (Subtype.val ⁻¹' D) = U ∩ p '' D := by
    ext b
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, x.val, hx, rfl⟩
    · rintro ⟨hb, x, hx, rfl⟩
      exact ⟨⟨x, hb⟩, hx, rfl⟩
  obtain ⟨x, hx, hu⟩ := hne
  refine ⟨?_, ⟨p x, hu, x, hx, rfl⟩, ?_⟩
  · rw [← he]
    exact hi _ (hD.preimage continuous_subtype_val)
  ext b
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff]
  tauto

end Q473.Strata

