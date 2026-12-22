import Q473Plus.Effect.RestrictedGeneric
import Q473Plus.Effect.RestrictedBasis
import Q473Plus.Effect.SectionDerivation
import Q473Plus.Effect.AlternatingFrames
import Q473Plus.Effect.CanonicalTransport
import Q473Plus.Effect.TransitionComparison
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential Opposite
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K J : Type} [Field K] {n : ℕ}
  (π : X ⟶ Spec (CommRingCat.of K)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
  (av : ∀ i, IsAffineOpen (U i)) (aw : ∀ i j, IsAffineOpen (U i ⊓ U j))

include aw in
theorem coordinate_canonical (a : Transitions U) (cover : iSup U = ⊤)
    (M L : X.Modules) (canonical : fixedCanonical π L)
    (d : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map π.base) M.val π.c)
    (w : AlternatingSections M L n)
    (f : ∀ i, SheafOfModules.over L (U i) ≅ SheafOfModules.unit _)
    (x : ∀ i, Fin n → Γ(X,U i))
    (frame : ∀ i, frameOfIso L (U i) (f i) =
      w.value (U i) (fun k => d.d (X := op (U i)) (x i k))) :
    letI := baseField π
    letI : ∀ i, Algebra K Γ(X,U i) := fun i => (baseRing π (U i)).toAlgebra
    letI : ∀ i, IsScalarTower K Γ(X,U i) X.functionField := fun _ => affine_base_tower π
    letI : ∀ i, IsFractionRing Γ(X,U i) X.functionField :=
      fun i => functionField_isFractionRing_of_isAffineOpen X _ (av i)
    letI : ∀ i j, Nonempty (U i ⊓ U j : X.Opens) := fun _ _ => affine_meet_nonempty
    ∀ b : ∀ i, Basis (Fin n) Γ(X,U i) (KaehlerDifferential K Γ(X,U i)),
      (∀ i k, b i k = D K Γ(X,U i) (x i k)) →
      (∀ i j, X.germToFunctionField (U i ⊓ U j) (a.val i j) =
        (overlapBasis X.functionField (nonZeroDivisors Γ(X,U j)) (b j)).det
          (overlapBasis X.functionField (nonZeroDivisors Γ(X,U i)) (b i))) →
      fixedCanonical π a.line := by
  let _ := baseField π
  let _ : ∀ i, Algebra K Γ(X,U i) := fun i => (baseRing π (U i)).toAlgebra
  have : ∀ i, IsScalarTower K Γ(X,U i) X.functionField := fun _ => affine_base_tower π
  have : ∀ i, IsFractionRing Γ(X,U i) X.functionField :=
    fun i => functionField_isFractionRing_of_isAffineOpen X _ (av i)
  have : ∀ i j, Nonempty (U i ⊓ U j : X.Opens) := fun _ _ => affine_meet_nonempty
  intro b hb det
  suffices Nonempty (a.line ≅ L) from fixedCanonical_transport π this.some.symm canonical
  apply transition_comparison a cover L f
  intro i j
  let _ := (baseRing π (U i ⊓ U j)).toAlgebra
  have := affine_base_tower π (V := U i ⊓ U j)
  have := functionField_isFractionRing_of_isAffineOpen X _ (aw i j)
  obtain ⟨c,hc⟩ := restricted_basis π (av i) (aw i j) inf_le_left (b i) (x i) (hb i)
  obtain ⟨q,hq⟩ := restricted_basis π (av j) (aw i j) inf_le_right (b j) (x j) (hb j)
  obtain ⟨l,hl⟩ := section_derivation π M d (U i ⊓ U j)
  refine alternating_frame_rule a w f (fun t k => d.d (X := op (U t)) (x t k)) frame i j q c l ?_ ?_ ?_
  · intro k
    rw [hc,hl]
    exact (d.d_map (homOfLE inf_le_left).op (x i k)).symm
  · intro k
    rw [hq,hl]
    exact (d.d_map (homOfLE inf_le_right).op (x j k)).symm
  · apply X.germToFunctionField_injective (U i ⊓ U j)
    rw [det, ← restricted_generic_basis π (av i) (aw i j) inf_le_left (b i) (x i) (hb i) c hc,
      ← restricted_generic_basis π (av j) (aw i j) inf_le_right (b j) (x j) (hb j) q hq,
      overlap_det]
    rfl
end
end Q473Plus.Effect.Payload
