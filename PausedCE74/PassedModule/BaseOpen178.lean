import Mathlib
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cartier473
variable {X Y B : Scheme.{0}} (p : X ⟶ B) (q : Y ⟶ B)

theorem baseOpen178 (U : B.Opens) :
    (pullback.fst p q) ⁻¹ᵁ (p ⁻¹ᵁ U) = (pullback.snd p q) ⁻¹ᵁ (q ⁻¹ᵁ U) := by
  change (pullback.fst p q ≫ p) ⁻¹ᵁ U = (pullback.snd p q ≫ q) ⁻¹ᵁ U
  rw [pullback.condition]

theorem baseBasic178 (U : B.Opens) (h : Γ(B,U)) :
    (pullback.fst p q) ⁻¹ᵁ (X.basicOpen ((p.app U).hom h)) =
    (pullback.snd p q) ⁻¹ᵁ (Y.basicOpen ((q.app U).hom h)) := by
  have e := baseOpen178 p q (B.basicOpen h)
  rw [Scheme.preimage_basicOpen p, Scheme.preimage_basicOpen q] at e
  exact e

theorem baseCover178 {ι κ : Type} (Z : Set X) (U : ι → X.Opens) (V : κ → Y.Opens)
    (hu : Zᶜ = ⋃ i, (U i : Set X)) (hv : ∀ y : Y, ∃ j, y ∈ V j) :
    ((pullback.fst p q) ⁻¹' Z)ᶜ =
      ⋃ a : ι × κ, ((pullback.fst p q ⁻¹ᵁ U a.1 ⊓ pullback.snd p q ⁻¹ᵁ V a.2 :
        (pullback p q).Opens) : Set ↥(pullback p q : Scheme.{0})) := by
  ext z
  change (pullback.fst p q) z ∈ Zᶜ ↔ _
  rw [hu, Set.mem_iUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := hv ((pullback.snd p q) z)
    exact ⟨(i,j),hi,hj⟩
  · rintro ⟨a,ha⟩
    exact ⟨a.1,ha.1⟩
end Cartier473

