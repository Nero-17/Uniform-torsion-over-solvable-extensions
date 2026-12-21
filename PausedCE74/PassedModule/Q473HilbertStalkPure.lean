import Q473HilbertActualLower
import Q473HilbertEmbeddedGlue
import Q473HilbertLengthsBound
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_stalk_pure_glued473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y E : Scheme.{0}} [IsReduced X] [IsIntegral Y] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (zero : Y ⟶ Z) (hz : zero ≫ u = 𝟙 Y) (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
    {v : E ⟶ X} {r : ℕ}
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames v U F K n r orbit)
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) (H.maps U p families) valid)
    (V : X → Set X) (ho : ∀ x, IsOpen (V x))
    (hi : ∀ x, IsIrreducible (V x)) (hx : ∀ x, x ∈ V x)
    (A B : X → Type) [∀ x, CommRing (A x)] [∀ x, IsDomain (A x)]
    [∀ x, CommRing (B x)] [∀ x, IsDomain (B x)]
    [∀ x, Algebra K (A x)] [∀ x, Algebra K (B x)]
    [∀ x, Algebra.FiniteType K (A x)] [∀ x, Algebra.FiniteType K (B x)]
    (f : ∀ x, A x →ₐ[K] B x)
    (idx : X → U.I₀) (lift : ∀ x, PrimeSpectrum (B x) → U.X (idx x))
    (target : ∀ x, PrimeSpectrum (A x) → Y)
    (sinj : ∀ x, Function.Injective (fun t => U.f (idx x) (lift x t)))
    (op : ∀ x, IsOpenMap (target x))
    (inside : ∀ x t, U.f (idx x) (lift x t) ∈ V x)
    (centre : ∀ x, ∃ t, U.f (idx x) (lift x t) = x)
    (square : ∀ x t, H.maps U p families (idx x) (lift x t) =
      target x (PrimeSpectrum.comap (f x).toRingHom t))
    (pureDim : ∀ x y, sSup (hilbert473Lengths (B x)) = sSup (hilbert473Lengths (B y)))
    [Algebra K Y.functionField] (d : ℕ)
    (hn : Algebra.trdeg K Y.functionField = d)
    (dn : topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = d)
    (targetBound : ∀ x, sSup (hilbert473Lengths (A x)) ≤ d)
    (componentBound : ∀ W : irreducibleComponents X,
      topologicalKrullDim W.val ≤
        ((sSup (hilbert473Lengths (B (genericPoints.ofComponent W).val)) : ℕ) : WithBot ℕ∞))
    (models : ∀ (g : X ⟶ Y), (∀ i, U.f i ≫ g = H.maps U p families i) → ∀ (W : irreducibleComponents X),
      g (genericPoints.ofComponent W).val = genericPoint Y →
      ∃ (T : Scheme.{0}) (_ : IsIntegral T) (i : T ⟶ X)
        (hi : i (genericPoint T) = (genericPoints.ofComponent W).val) (m : ℕ),
        topologicalKrullDim W.val = m ∧
        ∀ h : (i ≫ g) (genericPoint T) = genericPoint Y,
          letI := ((branchGenericMap (i ≫ g) h).comp
            (algebraMap K Y.functionField)).toAlgebra
          Algebra.trdeg K T.functionField = m) :
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧
      g ≫ q = p ∧ Function.Bijective g ∧ IsIntegral X ∧
      ∀ x, ∃ W : Set Y, IsOpen W ∧ W.Nonempty ∧ W ⊆ g '' V x := by
  obtain ⟨g, ⟨hg,hp,bij,_⟩, _⟩ := hilbert_embedded_orbit_glued473 U p q H u families
    α field rep valid orbit D ok zero hz ambient embedded data classes
  have localEq (x : X) (t : PrimeSpectrum (B x)) :
      g (U.f (idx x) (lift x t)) = H.maps U p families (idx x) (lift x t) := by
    rw [← hg]
    rfl
  obtain ⟨W, _, lower⟩ := hilbert_actual_dominant_lower g bij.2 K d hn dn (models g hg)
  rw [dn] at lower
  have dim := lower.trans (componentBound W)
  rw [Nat.cast_le] at dim
  have comparison (x : X) : sSup (hilbert473Lengths (A x)) ≤
      sSup (hilbert473Lengths (B x)) := by
    rw [pureDim x (genericPoints.ofComponent W).val]
    exact (targetBound x).trans dim
  have patches (x : X) : ∃ W : Set Y, IsOpen W ∧ W.Nonempty ∧ W ⊆ g '' V x :=
    hilbert473_finite_type_patch g (V x) (f x) (comparison x) bij.1
      (fun y => U.f (idx x) (lift x y)) (target x) (sinj x) (op x) (inside x)
      (fun y => (localEq x y).trans (square x y))
  exact ⟨g,hg,hp,bij,hilbert_integral_of_local_images g bij
    (fun x => ⟨V x,ho x,hi x,hx x,patches x⟩),patches⟩

end Q473Plus.Effect.Payload
