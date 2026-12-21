import Q473HilbertProperDrop
import Q473HilbertJointDirect
import Q473HilbertActualLower
import ClassPurity
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_affine_drop473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
    [Algebra K Y.functionField] (d : ℕ)
    (hn : Algebra.trdeg K Y.functionField = d)
    (dn : topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = d)
    (models : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p → ∀ (W : irreducibleComponents X),
      g (genericPoints.ofComponent W).val = genericPoint Y →
      ∃ (B : Scheme.{0}) (_ : IsIntegral B) (i : B ⟶ X)
        (hi : i (genericPoint B) = (genericPoints.ofComponent W).val) (m : ℕ),
        topologicalKrullDim W.val = m ∧
        ∀ h : (i ≫ g) (genericPoint B) = genericPoint Y,
          letI := ((branchGenericMap (i ≫ g) h).comp
            (algebraMap K Y.functionField)).toAlgebra
          Algebra.trdeg K B.functionField = m)
    (chart : ∀ x : X, ∃ U : Set X, IsOpen U ∧ IsIrreducible U ∧ x ∈ U)
    (branchLower : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ W : irreducibleComponents X, g (genericPoints.ofComponent W).val = genericPoint Y →
      ∀ C : irreducibleComponents X,
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' C.val) →
      topologicalKrullDim W.val ≤ topologicalKrullDim C.val)
    (affine : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ C : irreducibleComponents X,
      ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B) (_ : IsDomain A) (_ : IsDomain B)
        (_ : Algebra K A) (_ : Algebra K B) (_ : Algebra.FiniteType K A)
        (_ : Algebra.FiniteType K B) (f : A →ₐ[K] B)
        (source : PrimeSpectrum B → X) (target : PrimeSpectrum A → Y),
        Function.Injective source ∧ IsOpenMap target ∧ (∀ t, source t ∈ C.val) ∧
        (∀ t, g (source t) = target (PrimeSpectrum.comap f.toRingHom t)) ∧
        topologicalKrullDim C.val = ↑(sSup (hilbert473Lengths B)) ∧
        sSup (hilbert473Lengths A) = d) :
    IsIntegral X := by
  obtain ⟨g, ⟨hg, hp, bij, _⟩, _⟩ := hilbert_joint_direct473 U p q H u families
    α field rep valid orbit D ok ambient embedded
  obtain ⟨W, hit, lower⟩ := hilbert_actual_dominant_lower g bij.2 K d hn dn (models g hg hp)
  refine hilbert_integral_of_component_images g bij chart ?_
  intro C
  by_contra missing
  obtain ⟨A,B,rA,rB,iA,iB,aA,aB,tA,tB,f,source,target,sinj,op,inside,square,dimB,dimA⟩ :=
    affine g hg hp C
  have bad : ¬ Function.Injective f := fun inj =>
    missing (hilbert473_affine_patch g C.val f inj source target op inside square)
  have drop := hilbert473_proper_image_drop f bad (by
    intro I J hI hJ lt eq
    let i : PrimeSpectrum B := ⟨I,hI⟩
    let j : PrimeSpectrum B := ⟨J,hJ⟩
    have e : PrimeSpectrum.comap f.toRingHom i = PrimeSpectrum.comap f.toRingHom j :=
      PrimeSpectrum.ext eq
    have ij : i = j := sinj (bij.1 ((square i).trans
      ((congrArg target e).trans (square j).symm)))
    exact lt.ne (congrArg PrimeSpectrum.asIdeal ij))
  rw [dimA] at drop
  apply (not_lt_of_ge (lower.trans (branchLower g hg hp W hit C missing)))
  rw [dimB, dn]
  exact_mod_cast drop
end Q473Plus.Effect.Payload
