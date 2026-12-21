import BaseOpen178
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cartier473
variable {X Y B : Scheme.{0}} (p : X ⟶ B) (q : Y ⟶ B)

theorem baseRectangles984 (U U' : X.Opens) (V V' : Y.Opens) (A : B.Opens) :
    ((pullback.fst p q ⁻¹ᵁ U ⊓ pullback.snd p q ⁻¹ᵁ V) ⊓
     (pullback.fst p q ⁻¹ᵁ U' ⊓ pullback.snd p q ⁻¹ᵁ V')) ⊓
      pullback.fst p q ⁻¹ᵁ (p ⁻¹ᵁ A) =
    pullback.fst p q ⁻¹ᵁ (U ⊓ U') ⊓
      pullback.snd p q ⁻¹ᵁ ((V ⊓ V') ⊓ q ⁻¹ᵁ A) := by
  rw [baseOpen178 p q A]
  ext z
  exact ⟨fun ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,e⟩ => ⟨⟨a,c⟩,⟨⟨b,d⟩,e⟩⟩,
    fun ⟨⟨a,c⟩,⟨⟨b,d⟩,e⟩⟩ => ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,e⟩⟩

theorem baseRestrictedCover984 {ι κ : Type} (Z : Set X) (U : ι → X.Opens) (V : κ → Y.Opens)
    (hu : Zᶜ = ⋃ i, (U i : Set X)) (hv : ∀ y : Y, ∃ j, y ∈ V j) (A : B.Opens) :
    ((pullback.fst p q) ⁻¹' Z)ᶜ ∩
      ((pullback.fst p q ⁻¹ᵁ (p ⁻¹ᵁ A)) : Set ↥(pullback p q : Scheme.{0})) =
      ⋃ a : ι × κ, ((pullback.fst p q ⁻¹ᵁ U a.1 ⊓
        pullback.snd p q ⁻¹ᵁ (V a.2 ⊓ q ⁻¹ᵁ A) : (pullback p q).Opens) :
          Set ↥(pullback p q : Scheme.{0})) := by
  rw [baseCover178 p q Z U V hu hv,baseOpen178 p q A]
  ext z
  rw [Set.mem_inter_iff,Set.mem_iUnion,Set.mem_iUnion]
  exact ⟨fun ⟨⟨a,h,k⟩,l⟩ => ⟨a,h,k,l⟩,fun ⟨a,h,k,l⟩ => ⟨⟨a,h,k⟩,l⟩⟩

#print axioms baseRestrictedCover984
end Cartier473
