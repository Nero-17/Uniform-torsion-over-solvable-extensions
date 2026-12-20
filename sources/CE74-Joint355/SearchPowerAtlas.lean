import SearchBoundFieldSearch
import SearchTraceCompare
import SearchRelativePower
namespace Q473Plus.Effect.FiniteProof
open NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 3000000
variable {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (machine : UniformLogMachine)
  (L : Type) [Field L] [Countable L] [Encodable L] [DecidableEq L]
  [Algebra K L] [FiniteDimensional K L] [NumberField L] (ι : L →ₐ[K] Ω)
  (α : L) (f : Coeff) (rep : Payload.Represents f α)
  {m z : ℕ} (b : Module.Basis (Fin m) K L) (w : Fin m → L) (he : w = ⇑b)
  (degree : z = Module.finrank ℚ L) (v : Fin z → L)
  (hit : ∀ i j, ∃ n, traceColumnTest v i j n = true)
  (disc : (NumberField.discr L).natAbs ≤ discCodeBound (basisMatrixCode v hit))
  (empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)

def powerNumberAtlas :
    {D : AtlasFieldDisc K Ω machine.solver //
      D.field = f ∧ fieldShape D.field = true ∧
      (∃ h : D.L = L, cast h D.α = α ∧ ∀ x : D.L, D.omegaL.algebraMap x = ι (cast h x)) ∧
      ∀ k : K, D.omegaL.algebraMap (D.extensions.algebraMap k) = algebraMap K Ω k} := by
  letI : Algebra L Ω := ι.toRingHom.toAlgebra
  have hw : Algebra.adjoin K (Set.range w) = ⊤ := by
    rw [he]
    apply top_unique
    intro x _
    have h : Submodule.span K (Set.range b) ≤ (Algebra.adjoin K (Set.range b)).toSubmodule :=
      Submodule.span_le.mpr Algebra.subset_adjoin
    exact h (by rw [b.span_eq]; trivial : x ∈ Submodule.span K (Set.range b))
  have table : (NumberField.discr L).natAbs ≤ traceDiscriminant (basisMatrixCode v hit) := by
    rw [← discCodeBound_eq]
    exact disc
  let D : AtlasFieldDisc K Ω machine.solver :=
    { L := L, m := m, z := z, w := w, hw := hw, F := basisEquations b w he,
      hF := basisEquations_spec L b w he, basis := degree, M := basisMatrixCode v hit,
      table := table, α := α, field := f, hf := rep,
      solve := fieldDecision decideAtlas α f rep,
      correct := fieldDecision_correct decideAtlas α f rep decideAtlas_correct,
      empty := empty, solverCorrect := machine.correct }
  exact ⟨D,rfl,fieldShape_of_rep rep,⟨rfl,rfl,fun _ => rfl⟩,ι.commutes⟩
#print axioms powerNumberAtlas
end Q473Plus.Effect.FiniteProof
