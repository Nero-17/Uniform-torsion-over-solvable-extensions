import Mathlib

namespace Q473.Strata

theorem shrinkOverOpen {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (p : X → B) {U : Set B} {D : Set X} (hU : IsOpen U) (hD : IsOpen D)
    (hop : IsOpenMap (fun x : ↥(p ⁻¹' U) => (⟨p x.val, x.property⟩ : U)))
    (hne : (D ∩ p ⁻¹' U).Nonempty) :
    IsOpen (U ∩ p '' D) ∧ (U ∩ p '' D).Nonempty ∧
    (U ∩ p '' D)ᶜ = Uᶜ ∪ (U ∩ (p '' D)ᶜ) := by
  have hi : IsOpenMap (fun x : ↥(p ⁻¹' U) => p x.val) :=
    (show IsOpenMap (Subtype.val : U → B) from hU.isOpenMap_subtypeVal).comp hop
  have he : (fun x : ↥(p ⁻¹' U) => p x.val) '' (Subtype.val ⁻¹' D) = U ∩ p '' D := by
    apply Set.ext
    intro b
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, x.val, hx, rfl⟩
    · rintro ⟨hb, x, hx, rfl⟩
      exact ⟨⟨x, hb⟩, hx, rfl⟩
  obtain ⟨x, hx, hu⟩ := hne
  refine ⟨?_, ⟨p x, hu, x, hx, rfl⟩, ?_⟩
  · rw [← he]
    exact hi _ (hD.preimage continuous_subtype_val)
  apply Set.ext
  intro b
  by_cases hb : b ∈ U <;> simp [hb]

theorem shrinkOverOpenLive {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (p : X → B) {U : Set B} {D : Set X} (hU : IsOpen U) (hD : IsOpen D)
    (hop : IsOpenMap (fun x : ↥(p ⁻¹' U) => (⟨p x.val, x.property⟩ : U)))
    (hne : (D ∩ p ⁻¹' U).Nonempty) (s : ℕ)
    (dim : ∀ b ∈ U, topologicalKrullDim ↥(p ⁻¹' {b}) ≤ s) :
    IsOpen (U ∩ p '' D) ∧ (U ∩ p '' D).Nonempty ∧
    (∀ b ∈ U ∩ p '' D, (∃ y ∈ D, p y = b) ∧ topologicalKrullDim ↥(p ⁻¹' {b}) ≤ s) ∧
    (∀ b ∈ U ∩ (p '' D)ᶜ, (∀ y ∈ D, p y ≠ b) ∧ topologicalKrullDim ↥(p ⁻¹' {b}) ≤ s) := by
  obtain ⟨ho, hn, _⟩ := shrinkOverOpen p hU hD hop hne
  exact ⟨ho, hn, fun b hb => ⟨hb.2, dim b hb.1⟩,
    fun b hb => ⟨fun y hy e => hb.2 ⟨y, hy, e⟩, dim b hb.1⟩⟩

end Q473.Strata
