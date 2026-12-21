import Mathlib
open AlgebraicGeometry CategoryTheory
namespace Q473Plus.Effect.FiniteProof
set_option backward.isDefEq.respectTransparency false in
theorem mainAffineCover132 {I K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of K)) {R : I → CommRingCat.{0}}
    (U : ∀ i, Spec (R i) ⟶ X) [∀ i, IsOpenImmersion (U i)]
    (cover : ∀ x : X, ∃ i, x ∈ Set.range (U i))
    (L : Type) [Field L] [Algebra K L] (A : I → Type)
    (param : ∀ i, A i → {g : Spec (CommRingCat.of L) ⟶ Spec (R i) //
      g ≫ U i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L))})
    (surj : ∀ i, Function.Surjective (param i)) :
    ∃ chart : (Σ i, A i) → {g : Spec (CommRingCat.of L) ⟶ X //
      g ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L))}, Function.Surjective chart := by
  refine ⟨fun z => ⟨(param z.1 z.2).val ≫ U z.1, by
    rw [Category.assoc]
    exact (param z.1 z.2).property⟩, ?_⟩
  intro y
  obtain ⟨i, hi⟩ := cover (y.val (IsLocalRing.closedPoint L))
  have hr : Set.range y.val ⊆ Set.range (U i) := by
    rintro _ ⟨x, rfl⟩
    rw [show x = IsLocalRing.closedPoint L from Subsingleton.elim _ _]
    exact hi
  let g := IsOpenImmersion.lift (U i) y.val hr
  have hg : g ≫ U i = y.val := IsOpenImmersion.lift_fac (U i) y.val hr
  have hp : g ≫ U i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    rw [← Category.assoc, hg]
    exact y.property
  obtain ⟨a, ha⟩ := surj i ⟨g, hp⟩
  refine ⟨⟨i, a⟩, Subtype.ext ?_⟩
  change (param i a).val ≫ U i = y.val
  rw [ha]
  exact hg
#print axioms mainAffineCover132
end Q473Plus.Effect.FiniteProof
