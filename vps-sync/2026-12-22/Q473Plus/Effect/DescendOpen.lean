import Mathlib
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {X : Scheme.{0}} {K L : Type} [Field K] [Field L]
  (π : X ⟶ Spec (CommRingCat.of K)) (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))

theorem descend_open (U : Set ↥(pullback π f)) (op : IsOpen U) (ne : U.Nonempty)
    (avoid : ∀ z : Spec (CommRingCat.of L) ⟶ pullback π f, z ≫ pullback.snd π f = 𝟙 _ →
      z (IsLocalRing.closedPoint L) ∉ U) :
    IsOpen (pullback.fst π f '' U) ∧ (pullback.fst π f '' U).Nonempty ∧
      ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
        y (IsLocalRing.closedPoint K) ∉ pullback.fst π f '' U := by
  refine ⟨(pullback.fst π f).isOpenMap _ op, ne.image _, ?_⟩
  rintro y hy ⟨x,hx,he⟩
  let z := pullback.lift (f ≫ y) (𝟙 _) (show (f ≫ y) ≫ π = 𝟙 _ ≫ f by simp [hy])
  have hz : z ≫ pullback.snd π f = 𝟙 _ := pullback.lift_snd _ _ _
  obtain ⟨a,ha,_⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := pullback.fst π f) (g := y) x (IsLocalRing.closedPoint K) he
  let p := pullback.fst (pullback.fst π f) y
  let q := pullback.snd (pullback.fst π f) y
  have eq : p ≫ pullback.snd π f ≫ f = q := by
    rw [← pullback.condition,← Category.assoc,show p ≫ pullback.fst π f = q ≫ y from pullback.condition,Category.assoc,hy,Category.comp_id]
  have comp : (p ≫ pullback.snd π f) ≫ z = p := by
    apply pullback.hom_ext
    · simp only [Category.assoc,z,pullback.lift_fst]
      rw [← Category.assoc _ f,← Category.assoc p (pullback.snd π f ≫ f),eq]
      exact pullback.condition.symm
    · simp [hz]
  apply avoid z hz
  rw [Subsingleton.elim (IsLocalRing.closedPoint L) ((p ≫ pullback.snd π f) a),
    ← Scheme.Hom.comp_apply,comp]
  exact (show p a = x from ha).symm ▸ hx

theorem power_open {D T : Scheme.{0}} (j : D ⟶ pullback π f) [IsOpenImmersion j]
    (p : D ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compatible : p ≫ t = j ≫ pullback.snd π f)
    (Z : Set T) (closed : IsClosed Z) (proper : Zᶜ.Nonempty)
    (cover : ∀ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ →
      y (IsLocalRing.closedPoint L) ∈ Z) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
        y (IsLocalRing.closedPoint K) ∉ U := by
  let V := p ⁻¹' Zᶜ
  obtain ⟨_,ha,b,rfl⟩ := p.denseRange.inter_open_nonempty _ closed.isOpen_compl proper
  have ne : V.Nonempty := ⟨b,ha⟩
  refine ⟨_,descend_open π f (j '' V) (j.isOpenMap _ (closed.isOpen_compl.preimage p.continuous))
    (ne.image _) ?_⟩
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
