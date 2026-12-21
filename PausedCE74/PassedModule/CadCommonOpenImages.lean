import Mathlib

namespace Q473Plus.Cad

theorem actualImagesOfCommonOpen34
    {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (U : Subgroup G) (ho : IsOpen (U : Set G))
    (image : X → Subgroup G) (Y : Set X)
    (contained : ∀ x ∈ Y, U ≤ image x) :
    (image '' Y).Finite ∧
      ∀ x ∈ Y, Finite (G ⧸ image x) ∧ (image x).index ≤ U.index := by
  classical
  letI : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U ho
  letI := Fintype.ofFinite (G ⧸ U)
  let q : G → G ⧸ U := QuotientGroup.mk
  let code : (image '' Y) → Set (G ⧸ U) :=
    fun H => q '' (H.val : Set G)
  have recover (H : image '' Y) (g : G) :
      q g ∈ code H ↔ g ∈ H.val := by
    have le : U ≤ H.val := by
      obtain ⟨x, hx, h⟩ := H.property
      rw [← h]
      exact contained x hx
    constructor
    · rintro ⟨a, ha, eq⟩
      have h : a⁻¹ * g ∈ U := QuotientGroup.eq.mp eq
      simpa using H.val.mul_mem ha (le h)
    · intro hg
      exact ⟨g, hg, rfl⟩
  have inj : Function.Injective code := by
    intro H K eq
    apply Subtype.ext
    apply Subgroup.ext
    intro g
    rw [← recover H g, ← recover K g, eq]
  constructor
  · letI : Finite (image '' Y) := Finite.of_injective code inj
    exact Set.finite_def.mpr ⟨Fintype.ofFinite (image '' Y)⟩
  intro x hx
  let proj : (G ⧸ U) → (G ⧸ image x) :=
    Quotient.lift (fun g : G => (QuotientGroup.mk g : G ⧸ image x)) (by
      intro a b hab
      apply QuotientGroup.eq.mpr
      exact contained x hx (QuotientGroup.eq.mp
        (show (QuotientGroup.mk a : G ⧸ U) = QuotientGroup.mk b from Quotient.sound hab)))
  have onto : Function.Surjective proj := by
    intro z
    induction z using Quotient.inductionOn with
    | _ g => exact ⟨q g, rfl⟩
  exact ⟨Finite.of_surjective proj onto, Nat.card_le_card_of_surjective proj onto⟩

end Q473Plus.Cad
