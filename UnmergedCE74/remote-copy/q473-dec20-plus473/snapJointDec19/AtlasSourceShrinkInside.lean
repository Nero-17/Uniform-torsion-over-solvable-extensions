import AtlasSourceRestriction
import Q473Plus.Effect.CompactFibre
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5000

theorem sourceShrinkSurjective {D B : Scheme.{0}} (d : D ⟶ B) (U : B.Opens)
    (h : (U : Set B) ⊆ Set.range d) : Surjective (pullback.snd d U.ι) := by
  let V := d ⁻¹ᵁ U
  let l := pullback.lift V.ι (d ∣_ U) (show V.ι ≫ d = (d ∣_ U) ≫ U.ι by simp [V])
  constructor
  intro y
  obtain ⟨x,hx⟩ := h y.property
  have hxU : d x ∈ U := hx.symm ▸ y.property
  refine ⟨l ⟨x,hxU⟩, ?_⟩
  apply U.ι.isOpenEmbedding.injective
  have he : l ≫ pullback.snd d U.ι ≫ U.ι = V.ι ≫ d := by simp [l,V]
  exact (congrArg (fun m : V.toScheme ⟶ B => m ⟨x,hxU⟩) he).trans hx

theorem sourceShrinkInside {D B : Scheme.{0}} (d : D ⟶ B) [Smooth d]
    [IsDominant d] (U : B.Opens) [Nonempty U] :
    ∃ V : B.Opens, V ≤ U ∧ Nonempty V ∧ Surjective (pullback.snd d V.ι) := by
  obtain ⟨b⟩ := ‹Nonempty U›
  obtain ⟨_,hb,x,hx⟩ := d.denseRange.inter_open_nonempty _ U.isOpen ⟨b.val,b.property⟩
  let V := U ⊓ (⟨Set.range d, d.isOpenMap.isOpen_range⟩ : B.Opens)
  exact ⟨V,inf_le_left,⟨⟨_,hb,⟨x,hx⟩⟩⟩,sourceShrinkSurjective d V (fun _ y => y.2)⟩
#print axioms sourceShrinkInside
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
