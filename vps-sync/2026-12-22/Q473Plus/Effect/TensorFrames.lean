import Q473Plus.Effect.CutCount
import Q473Plus.Effect.RefineSame
import Q473Plus.Effect.BlockAt
import Q473Plus.Effect.LatticeStalk
import Q473Plus.Effect.LocalBasisSpan
import Q473Plus.Effect.CotangentFrames
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Payload
variable {k I : Type} [Field k] [Fintype I] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of k)) [Smooth π]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
theorem tensor_frames (n m : I → ℕ)
    : ∃ M, cotangentFrames π n m M := by
  classical
  letI := baseField π
  let L := tensorLattices π n m
  obtain ⟨e,he⟩ := L.stalk_iso (blockAt_generic π n m)
  refine ⟨L.bundle,L.germ_inj,e,?_⟩
  intro U ne aff hu
  letI := (baseRing π U).toAlgebra
  letI : IsScalarTower k Γ(X,U) X.functionField := affine_base_tower π
  letI := functionField_isFractionRing_of_isAffineOpen X U aff
  intro r b
  let P : BlockPatch π (genericPoint X) := ⟨U,hu,aff,r,b⟩
  have eq : {v | ∀ x ∈ U, v ∈ L.atPoint x} =
      (P.lattice n m : Set (differentialBlocks k X.functionField n m)) := by
    ext v
    constructor
    · intro h
      apply local_basis_span π U (blockBasis n m P.frame) v
      intro x hx
      obtain ⟨T,ht⟩ := (mem_blockAt π n m x v).mp (h x hx)
      obtain ⟨Q,sub,f,hf⟩ := (P.atMem hx).refine_same T.U T.mem
      refine ⟨Q.U,Q.mem,sub.trans inf_le_left,inferInstance,?_⟩
      have le : Q.lattice n m ≤ Submodule.span (imageRing π Q.U).toSubring
          (Set.range (blockBasis n m P.frame)) := by
        apply block_transition_le
        intro j l
        obtain ⟨i,rfl⟩ := f.surjective l
        rw [← hf i]
        change P.frame.coord j (P.frame i) ∈ (imageRing π Q.U).toSubring
        by_cases hji : i = j
        · subst i; simp [Module.Basis.coord_apply]
        · simp [Module.Basis.coord_apply,Ne.symm hji]
      exact le (T.restrict Q (sub.trans inf_le_right) n m v ht)
    · exact fun h x hx => P.mem_blockAt n m hx v h
  rw [he,eq]
  let A := (imageRing π U).toSubring
  have mapeq := Submodule.map_span (e.toLinearMap.restrictScalars A) (Set.range (blockBasis n m P.frame))
  rw [← Set.range_comp] at mapeq
  exact congrArg SetLike.coe mapeq
#print axioms tensor_frames
end Q473Plus.Effect.Degree
namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily Ranked
open UniformBombieriLang.BirationalTypes
variable {R : Type} [Field R] [CharZero R]
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
theorem coefficient_count {I L : Type} [Field L] [Algebra R L] [FiniteDimensional R L]
    [Fintype I] {J : I → Type} [∀ i, Finite (J i)]
    (A : ∀ i, Set (MvPolynomial (J i) R)) (D : ℕ)
    (citations : SchemeCitations)
    (geometry : ∀ {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
      {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of E))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t)
    (gt : ∀ i, ∀ {E K : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field K] [Algebra E K]
      (ι : R →+* E) (y : algebraPoints (MvPolynomial.map ι '' A i) K),
      GeneralType E (IntermediateField.adjoin E (Set.range y.val)))
    (bound : Ranked R → ℕ)
    (count : ∀ i d, 1 ≤ d → d ≤ D → Promised (cutRanked (A i) d) →
      familyBound (cutRanked (A i) d).family (bound (cutRanked (A i) d)))
    (hd : Module.finrank R L ≤ D) {Y : Type}
    (chart : (Σ i, points (A i) L) → Y) (cover : Function.Surjective chart) :
    Finite Y ∧ Nat.card Y ≤ ∑ i, degreeMaximum D (fun d => bound (cutRanked (A i) d)) := by
  apply cut_degree_charts A D (fun i d => bound (cutRanked (A i) d)) _ hd chart cover
  intro i d pos le
  apply count i d pos le
  change (cutFamily (A i) d).FibreGeneralType
  refine cut_general (A i) d (scheme_references citations) ?_ (gt i)
  intro E _ _ _ X _ t _ _ I _ g _
  exact ⟨projective_fin t g,geometry t g,tensor_frames t⟩
#print axioms coefficient_count
end Q473Plus.Effect.Degree
