import Q473Plus.Effect.ProperGraph
import Q473Plus.Effect.SmoothReduced
import Mathlib

namespace Q473Plus.Effect.Payload.Hilbert1152
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {K : Type} [Field K] [CharZero K] {X Y : Scheme.{0}}

def GeometricBijective (p : X ⟶ Y) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L],
    Function.Bijective (fun g : Spec (.of L) ⟶ X => g ≫ p)

/-- No connectedness is needed. The inverse image of each component
is itself an entire component, so no other component lies over it. -/
theorem branches (p : X ⟶ Y) [IsProper p] (h : GeometricBijective p) :
    IsFinite p ∧ ∀ C ∈ irreducibleComponents Y,
      ∃! D : Set X, D ∈ irreducibleComponents X ∧ p '' D = C := by
  letI : UniversallyInjective p := geometric_injective p (fun L _ _ => (h L).1)
  letI : Surjective p := geometric_surjective p (fun L _ _ => (h L).2)
  letI := LocallyQuasiFinite.of_injective p.injective
  refine ⟨IsFinite.of_isProper_of_locallyQuasiFinite p, ?_⟩
  let e : X ≃ₜ Y := (Equiv.ofBijective p ⟨p.injective,p.surjective⟩).toHomeomorphOfContinuousClosed
    p.continuous p.isClosedMap
  intro C hC
  have ran : (C ∩ Set.range p).Nonempty := by
    rw [p.surjective.range_eq, Set.inter_univ]
    exact hC.1.1
  refine ⟨p ⁻¹' C, ⟨preimage_mem_irreducibleComponents hC
    (show Topology.IsOpenEmbedding p from e.isOpenEmbedding) ran,
    Set.image_preimage_eq C p.surjective⟩, ?_⟩
  intro D hD
  rw [← hD.2, Set.preimage_image_eq _ p.injective]

/-- In particular this gives degree one at the generic point of every
component, including when the target is disconnected. -/
theorem residue_bijective (p : X ⟶ Y) (π : Y ⟶ Spec (.of K))
    (h : GeometricBijective p) (x : X) :
    Function.Bijective (p.residueFieldMap x).hom := by
  have hi := geometric_injective p (fun L _ _ => (h L).1)
  have he : UniversallyInjective p ↔
      Function.Injective p ∧ ∀ z, (p.residueFieldMap z).hom.IsPurelyInseparable :=
    (tfae_universallyInjective p).out 1 3
  have hp := (he.mp hi).2 x
  let ι : K →+* Y.residueField (p x) :=
    (Spec.preimage (Y.fromSpecResidueField (p x) ≫ π)).hom
  letI := ι.toAlgebra
  letI : CharZero (Y.residueField (p x)) :=
    charZero_of_injective_algebraMap (algebraMap K (Y.residueField (p x))).injective
  letI := (p.residueFieldMap x).hom.toAlgebra
  letI : IsPurelyInseparable (Y.residueField (p x)) (X.residueField x) := hp
  exact ⟨(p.residueFieldMap x).hom.injective,
    IsPurelyInseparable.surjective_algebraMap_of_isSeparable (Y.residueField (p x)) (X.residueField x)⟩

/-- Reduce the remaining normalization step to the affine ring maps of
the original projection. No choice of an integral target cover occurs. -/
theorem iso_iff_affine_surj (p : X ⟶ Y) [IsProper p]
    (π : Y ⟶ Spec (.of K)) [Smooth π] (h : GeometricBijective p) :
    IsIso p ↔ ∀ U : Y.Opens, IsAffineOpen U → Function.Surjective (p.app U) := by
  letI : IsFinite p := (branches p h).1
  letI : Surjective p := geometric_surjective p (fun L _ _ => (h L).2)
  letI : IsReduced Y := Q473Plus.Effect.RankTables.smoothReduced π
  constructor
  · intro hi U hU
    exact p.app_surjective U hU
  · intro ha
    letI : IsClosedImmersion p := isClosedImmersion_iff_isAffineHom.mpr ⟨inferInstance,ha⟩
    exact isIso_of_isClosedImmersion_of_surjective p

#print axioms branches
#print axioms residue_bijective
#print axioms iso_iff_affine_surj
end Q473Plus.Effect.Payload.Hilbert1152
