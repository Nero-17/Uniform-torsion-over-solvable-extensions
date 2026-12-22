import AtlasSectionDiffBasis19
import Q473Plus.Effect.CoordinateGenerators
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential Opposite
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4200
theorem differential_frames19 {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of K)) (L : X.Modules) (can : fixedCanonical π L)
    (r : ℕ) (dim : topologicalKrullDim X = r)
    {J : Type} (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (aff : ∀ i, IsAffineOpen (U i)) :
    letI : ∀ i, Algebra K Γ(X,U i) := fun i => (baseRing π (U i)).toAlgebra
    ∀ (x : ∀ i, Fin r → Γ(X,U i))
      (dual : ∀ i, (KaehlerDifferential K Γ(X,U i)) →ₗ[Γ(X,U i)] (Fin r → Γ(X,U i))),
      (∀ i j k, dual i (D K Γ(X,U i) (x i j)) k = if j = k then 1 else 0) →
      (∀ i, Submodule.span Γ(X,U i) (Set.range (fun j => D K Γ(X,U i) (x i j))) = ⊤) →
      ∃ (M : X.Modules)
        (d : PresheafOfModulesOfCommRing.Derivation
          (F := TopologicalSpace.Opens.map π.base) M.val π.c)
        (w : AlternatingSections M L r)
        (b : ∀ i, Basis (Fin r) Γ(X,U i) (KaehlerDifferential K Γ(X,U i)))
        (f : ∀ i, SheafOfModules.over L (U i) ≅ SheafOfModules.unit _),
        (∀ i j, b i j = D K Γ(X,U i) (x i j)) ∧
        ∀ i, frameOfIso L (U i) (f i) =
          w.value (U i) (fun k => d.d (X := op (U i)) (x i k)) := by
  obtain ⟨line,n,M,dim',⟨d,hd⟩,_,w,hw⟩ := can
  have eq : n = r := by exact_mod_cast dim'.symm.trans dim
  subst n
  letI : ∀ i, Algebra K Γ(X,U i) := fun i => (baseRing π (U i)).toAlgebra
  intro x dual h sp
  choose b hb using fun i => differential_basis19
    (fun j => D K Γ(X,U i) (x i j)) (dual i) (h i) (sp i)
  have gen := coordinate_generators π d hd w hw line
  choose f hf using fun i => gen (U i) (aff i) (b i) (x i) (hb i)
  exact ⟨M,d,w,b,f,hb,hf⟩
#print axioms differential_frames19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
