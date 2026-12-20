import AtlasSectionDiffFrames19
import AtlasSectionFourTransitions19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 4200
theorem differential_transitions19 {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of K)) (L : X.Modules) (can : fixedCanonical π L)
    (r : ℕ) (dim : topologicalKrullDim X = r)
    {J : Type} (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (av : ∀ i, IsAffineOpen (U i)) (aw : ∀ i j, IsAffineOpen (U i ⊓ U j))
    (cover : iSup U = ⊤) :
    letI := baseField π
    letI : ∀ i, Algebra K Γ(X,U i) := fun i => (baseRing π (U i)).toAlgebra
    letI : ∀ i, IsScalarTower K Γ(X,U i) X.functionField := fun i => affine_base_tower π
    letI : ∀ i, IsFractionRing Γ(X,U i) X.functionField :=
      fun i => functionField_isFractionRing_of_isAffineOpen X _ (av i)
    letI : ∀ i j, Nonempty (U i ⊓ U j : X.Opens) := fun _ _ => affine_meet_nonempty
    ∀ (b : ∀ i, Basis (Fin r) Γ(X,U i) (KaehlerDifferential K Γ(X,U i)))
      (x : ∀ i, Fin r → Γ(X,U i)), (∀ i k, b i k = D K Γ(X,U i) (x i k)) →
      ∃ a : Transitions U, fixedCanonical π a.line ∧ ∀ i j,
        X.germToFunctionField (U i ⊓ U j) (a.val i j) =
        (overlapBasis X.functionField (nonZeroDivisors Γ(X,U j)) (b j)).det
          (overlapBasis X.functionField (nonZeroDivisors Γ(X,U i)) (b i)) := by
  let _ := baseField π
  let _ : ∀ i, Algebra K Γ(X,U i) := fun i => (baseRing π (U i)).toAlgebra
  have : ∀ i, IsScalarTower K Γ(X,U i) X.functionField := fun _ => affine_base_tower π
  have : ∀ i, IsFractionRing Γ(X,U i) X.functionField :=
    fun i => functionField_isFractionRing_of_isAffineOpen X _ (av i)
  have : ∀ i j, Nonempty (U i ⊓ U j : X.Opens) := fun _ _ => affine_meet_nonempty
  intro b x hb
  obtain ⟨a,det⟩ := affine_differential_transitions π U av aw r b x hb
  have canonical := can
  obtain ⟨line,n,M,dim',⟨d,hd⟩,_,w,hw⟩ := can
  have eq : n = r := by exact_mod_cast dim'.symm.trans dim
  subst n
  have gen := coordinate_generators π d hd w hw line
  choose f hf using fun i => gen (U i) (av i) (b i) (x i) (hb i)
  exact ⟨a,coordinate_canonical π U av aw a cover M L canonical d w f x hf b hb det,det⟩
#print axioms differential_transitions19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
