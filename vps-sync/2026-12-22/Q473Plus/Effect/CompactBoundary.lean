import Q473Plus.Effect.CompactFibre
import Q473Plus.Effect.DenseDim
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
theorem fibre_integral_of_boundary {E : Type} [Field E] {B M U : Scheme.{0}}
    (π : M ⟶ B) (j : U ⟶ M) [IsOpenImmersion j] [GeometricallyIntegral (j ≫ π)]
    (b : Spec (CommRingCat.of E) ⟶ B) [IsReduced (pullback π b)]
    (r : ℕ) (dim : ∀ V ∈ irreducibleComponents ↥(pullback π b), r ≤ topologicalKrullDim ↥V)
    (drop : topologicalKrullDim ↥((pullback.fst π b) ⁻¹' (Set.range j)ᶜ) < r) :
    IsIntegral (pullback π b) := by
  let a := pullback.fst π b
  let l := pullback.snd j a
  have hi : IsIntegral (pullback j a) :=
    GeometricallyIntegral.geometrically_isIntegral b _ _
      ((IsPullback.of_hasPullback j a).paste_vert (IsPullback.of_hasPullback π b))
  have eq : Set.range l = a ⁻¹' Set.range j := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨pullback.fst j a y,by rw [← Scheme.Hom.comp_apply,pullback.condition];rfl⟩
    · rintro ⟨y,hy⟩
      obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := a) y x hy
      exact ⟨z,hz⟩
  have dense : Dense (Set.range l) := by
    apply dense_of_component_dim l.isOpenEmbedding.isOpen_range dim
    rw [eq];exact drop
  refine (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨?_,inferInstance⟩
  apply (irreducibleSpace_def _).mpr
  have hir := (IrreducibleSpace.isIrreducible_univ _).image l l.continuous.continuousOn
  rw [Set.image_univ] at hir
  change IsIrreducible (Set.univ : Set ↥(pullback π b))
  rw [← dense.closure_eq]
  exact hir.closure
#print axioms fibre_integral_of_boundary
end Q473Plus.Effect.Payload.GeometricFamily
