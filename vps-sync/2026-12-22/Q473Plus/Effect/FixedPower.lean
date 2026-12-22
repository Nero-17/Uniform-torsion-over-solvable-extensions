import Q473Plus.Effect.EncodedWitness
import Q473Plus.Effect.DescendOpen
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {X : Scheme.{0}} {K L : Type} [Field K] [Field L]
  (π : X ⟶ Spec (CommRingCat.of K)) (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))

theorem fixed_power_open {D T : Scheme.{0}} (j : D ⟶ pullback π f) [IsOpenImmersion j]
    (p : D ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compatible : p ≫ t = j ≫ pullback.snd π f)
    (Z : Set T) (closed : IsClosed Z) (proper : Zᶜ.Nonempty)
    (cover : ∀ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ →
      y (IsLocalRing.closedPoint L) ∈ Z) :
    let U := pullback.fst π f '' (j '' (p ⁻¹' Zᶜ)); IsOpen U ∧ U.Nonempty ∧
      ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
        y (IsLocalRing.closedPoint K) ∉ U := by
  dsimp only
  let V := p ⁻¹' Zᶜ
  obtain ⟨_,ha,b,rfl⟩ := p.denseRange.inter_open_nonempty _ closed.isOpen_compl proper
  have ne : V.Nonempty := ⟨b,ha⟩
  refine descend_open π f (j '' V) (j.isOpenMap _ (closed.isOpen_compl.preimage p.continuous))
    (ne.image _) ?_
  rintro z hz ⟨x,hx,he⟩
  have sub : Set.range z ⊆ Set.range j := by
    rintro _ ⟨a,rfl⟩
    rw [Subsingleton.elim a (IsLocalRing.closedPoint L)]
    exact ⟨x,he⟩
  let u := IsOpenImmersion.lift j z sub
  have hu : u ≫ j = z := IsOpenImmersion.lift_fac j z sub
  have eq : u (IsLocalRing.closedPoint L) = x := by
    apply j.isOpenEmbedding.injective
    change (u ≫ j) (IsLocalRing.closedPoint L) = j x
    rw [hu,he]
  have h := cover (u ≫ p) (by rw [Category.assoc,compatible,← Category.assoc,hu,hz])
  change p (u (IsLocalRing.closedPoint L)) ∈ Z at h
  rw [eq] at h
  exact hx h
end Q473Plus.Effect.Payload


