import Q473Plus.Effect.FieldSearch
import Q473Plus.Effect.BasisTraceCode
import Q473Plus.Effect.FieldCode
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open NumberField CategoryTheory AlgebraicGeometry Atlas
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 2400000
variable {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (machine : UniformLogMachine)
  (L : Type) [Field L] [Countable L] [DecidableEq L] [Encodable L]
  [Algebra K L] [FiniteDimensional K L] [NumberField L] [Algebra L Ω]
  {m z : ℕ} (w : Fin m → L) (hw : Algebra.adjoin K (Set.range w) = ⊤)
  (F : List (Formula K (Fin m))) (hF : relations w F)
  (basis : Module.Basis (Fin z) ℤ (𝓞 L)) (v : Fin z → L) (hv : ∀ i, v i = (basis i : L))
  (solve : Query L Empty → Bool)
  (correct : ∀ q, solve q = true ↔ Query.holds id q (Empty.elim : Empty → Ω))
  (empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)

def fieldOfBasis : AtlasField K Ω machine.solver := by
  let present := fieldPresentation v basis hv
  have hit : ∀ i j, ∃ n, traceColumnTest v i j n = true := by
    obtain ⟨h,_⟩ := basisMatrixCode_correct basis v hv
    exact h
  have table : ∀ i, basisMatrixCode v hit i = Algebra.leftMulMatrix basis (basis i) := by
    obtain ⟨h,ht,_⟩ := basisMatrixCode_correct basis v hv
    exact ht
  exact { L := L, m := m, z := z, w := w, hw := hw, F := F, hF := hF,
          basis := basis, M := basisMatrixCode v hit,
          table := table, α := present.1, field := present.2.val, hf := present.2.property,
          solve := solve, correct := correct, empty := empty, solverCorrect := machine.correct }
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
