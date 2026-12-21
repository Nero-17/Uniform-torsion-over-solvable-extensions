import Q473HilbertSectionsImage
import Q473HilbertJointAffineDrop
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_selected_sections473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
    (chartAffine : ∀ i, IsAffine (U.X i))
    (domains : ∀ x : X, IsDomain Γ(U.X (U.idx x), ⊤))
    (pure : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ i j : U.I₀, genericPoint Y ∈ g '' closure (Set.range (U.f i)) →
      (¬ ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g '' Set.range (U.f j)) →
      topologicalKrullDim (closure (Set.range (U.f i))) =
        topologicalKrullDim (closure (Set.range (U.f j))))
    (affine : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → g ≫ q = p →
      ∀ j : U.I₀,
      ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B) (_ : IsDomain A) (_ : IsDomain B)
        (_ : Algebra K A) (_ : Algebra K B) (_ : Algebra.FiniteType K A)
        (_ : Algebra.FiniteType K B) (f : A →ₐ[K] B)
        (source : PrimeSpectrum B → X) (target : PrimeSpectrum A → Y),
        Function.Injective source ∧ IsOpenMap target ∧ (∀ t, source t ∈ Set.range (U.f j)) ∧
        (∀ t, g (source t) = target (PrimeSpectrum.comap f.toRingHom t)) ∧
        topologicalKrullDim (closure (Set.range (U.f j))) = ↑(sSup (hilbert473Lengths B)) ∧
        sSup (hilbert473Lengths A) = d) :
    IsIntegral X := by
  have selected (x : X) :
      ∃ i, IsIrreducible (Set.range (U.f i)) ∧ x ∈ Set.range (U.f i) := by
    obtain ⟨f, _, he, _, hi, hx⟩ := hilbert_sections_image473 U chartAffine domains x
    rw [he] at hi hx
    exact ⟨U.idx x, hi, hx⟩
  have chart : ∀ x : X, ∃ V : Set X, IsOpen V ∧ IsIrreducible V ∧ x ∈ V := by
    intro x
    obtain ⟨i, hiChart, y, hy⟩ := selected x
    exact ⟨_, (U.f i).isOpenEmbedding.isOpen_range, hiChart, y, hy⟩
  have coverComponent (C : irreducibleComponents X) :
      ∃ i, C.val = closure (Set.range (U.f i)) := by
    obtain ⟨x, hx⟩ := C.property.1.1
    obtain ⟨i, hiChart, y, hy⟩ := selected x
    have ho := (U.f i).isOpenEmbedding.isOpen_range
    have sub : Set.range (U.f i) ⊆ C.val := by
      intro z hz
      let W : irreducibleComponents X :=
        ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
      have e := (Q473Plus.Volume.component_eq_of_irreducible_neighbourhood ho hiChart
        (show x ∈ Set.range (U.f i) from ⟨y,hy⟩) C hx).trans
          (Q473Plus.Volume.component_eq_of_irreducible_neighbourhood ho hiChart hz W
            mem_irreducibleComponent).symm
      rw [e]
      exact mem_irreducibleComponent
    refine ⟨i, Set.Subset.antisymm ?_ (closure_minimal sub (isClosed_of_mem_irreducibleComponents C.val C.property))⟩
    intro z hz
    rw [mem_closure_iff]
    intro V hV hzV
    obtain ⟨w, _, hwV, hw⟩ := C.property.1.2 V (Set.range (U.f i)) hV ho
      ⟨z, hz, hzV⟩ ⟨x, hx, y, hy⟩
    exact ⟨w, hwV, hw⟩
  refine hilbert_joint_affine_drop473 U p q H u families α field rep valid orbit D ok
    ambient embedded d hn dn models chart ?_ ?_
  · intro g hg hp W hit C missing
    obtain ⟨i, hi⟩ := coverComponent W
    obtain ⟨j, hj⟩ := coverComponent C
    rw [hi, hj]
    apply le_of_eq
    apply pure g hg hp i j
    · refine ⟨(genericPoints.ofComponent W).val, ?_, hit⟩
      rw [← hi]
      have spec : closure ({(genericPoints.ofComponent W).val} : Set X) = W.val := by
        exact genericPoints.isGenericPoint_ofComponent W
      rw [← spec]
      exact subset_closure (Set.mem_singleton _)
    · intro h
      obtain ⟨V, ho, hnV, sub⟩ := h
      apply missing
      rw [hj]
      exact ⟨V, ho, hnV, sub.trans (Set.image_mono subset_closure)⟩
  · intro g hg hp C
    obtain ⟨j, hj⟩ := coverComponent C
    rw [hj]
    obtain ⟨A,B,rA,rB,iA,iB,aA,aB,tA,tB,f,source,target,sinj,op,inside,square,dimB,dimA⟩ :=
      affine g hg hp j
    exact ⟨A,B,rA,rB,iA,iB,aA,aB,tA,tB,f,source,target,sinj,op,
      fun t => subset_closure (inside t),square,dimB,dimA⟩
end Q473Plus.Effect.Payload


