import Positive
import A979
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GeometricFamily
set_option maxHeartbeats 4400000 in
set_option synthInstance.maxSize 1800 in
theorem validatedPositivePartial {K : Type} [Field K] [NumberField K] [DecidableEq K] {T : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K)) {I : Type} [Fintype I] (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)] (empty : emptyLogReference t) (ref : primeSolverReference) (citations : SchemeCitations) {n : ℕ} (pos : 0 < n) (dim : topologicalKrullDim T = n) (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = n) (ext : NormalizedExtension)
    {W : Scheme.{0}} (p : W.PartialMap T) [IsDominant p.hom] :
    ExactAnswer t ref (fun Z => IsClosed Z ∧ genericPoint T ∉ Z ∧
      (∀ y : Spec (CommRingCat.of K) ⟶ T, y ≫ t = 𝟙 _ →
        y (IsLocalRing.closedPoint K) ∈ Z) ∧
      ∃ D : Set W, IsClosed D ∧ D ≠ Set.univ ∧
        {w | ∃ y : Spec (CommRingCat.of K) ⟶ T, y ≫ t = 𝟙 _ ∧
          ∃ x : p.domain, p.domain.ι x = w ∧ p.hom x = y (IsLocalRing.closedPoint K)} ⊆ D ∧
        (Set.range p.domain.ι)ᶜ ⊆ D) := by
  obtain ⟨R, ring, dom, alg, j, imm, r, base, closed, miss, cover⟩ :=
    validatedPositive t g empty ref citations pos dim general ext
  refine ⟨R, ring, dom, alg, j, imm, r, base, closed, miss, cover, ?_⟩
  refine Ranked.ChildTags.ce979_exceptional_pullback p _ closed ?_ _ ?_
  · intro eq
    apply miss
    rw [eq]
    exact Set.mem_univ _
  · rintro x ⟨y, hy, z, hz, he⟩
    have ez : z = x := p.domain.ι.isOpenEmbedding.injective hz
    subst z
    rw [he]
    exact cover y hy
#print axioms validatedPositivePartial
end Q473Plus.Effect.Payload
