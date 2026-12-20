import SearchNumberAtlas
import SearchFieldCode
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
  {m z : ℕ} (w : Fin m → L) (hw : Algebra.adjoin K (Set.range w) = ⊤)
  (F : List (Formula K (Fin m))) (hF : relations w F)
  (basis : Module.Basis (Fin z) ℤ (𝓞 L)) (v : Fin z → L) (hv : ∀ i, v i = (basis i : L))
  (empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)

def codedNumberAtlas :
    {D : AtlasField K Ω machine.solver //
      D.field = f ∧ fieldShape D.field = true ∧
      (∃ h : D.L = L, cast h D.α = α ∧ ∀ x : D.L, D.omegaL.algebraMap x = ι (cast h x)) ∧
      ∀ k : K, D.omegaL.algebraMap (D.extensions.algebraMap k) = algebraMap K Ω k} := by
  letI : Algebra L Ω := ι.toRingHom.toAlgebra
  have hit : ∀ i j, ∃ n, traceColumnTest v i j n = true := by
    obtain ⟨h,_⟩ := basisMatrixCode_correct basis v hv
    exact h
  have table : ∀ i, basisMatrixCode v hit i = Algebra.leftMulMatrix basis (basis i) := by
    obtain ⟨h,ht,_⟩ := basisMatrixCode_correct basis v hv
    exact ht
  let D : AtlasField K Ω machine.solver :=
    { L := L, m := m, z := z, w := w, hw := hw, F := F, hF := hF,
      basis := basis, M := basisMatrixCode v hit, table := table, α := α, field := f, hf := rep,
      solve := fieldDecision decideAtlas α f rep,
      correct := fieldDecision_correct decideAtlas α f rep decideAtlas_correct,
      empty := empty, solverCorrect := machine.correct }
  exact ⟨D,rfl,fieldShape_of_rep rep,⟨rfl,rfl,fun _ => rfl⟩,ι.commutes⟩
#print axioms codedNumberAtlas
end Q473Plus.Effect.FiniteProof
