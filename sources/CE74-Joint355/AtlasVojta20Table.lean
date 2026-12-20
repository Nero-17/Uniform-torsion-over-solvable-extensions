import SearchExtend19Hit
import Q473Plus.Effect.SeedAtlas
namespace Q473Plus.Effect.FiniteProof
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked.ChildTags Atlas Extend19
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] [NumberField K] {a : Ranked K} {n : ℕ}

def finiteSeedTable (C : SeedAtlas a n)
    (L : {F : IntermediateField K (AlgebraicClosure K) // FiniteDimensional K F}) : Prop :=
  let ps := C.E.map (fun p => p.poly id)
  ∃ i j : ℕ, ∃ hi : absoluteAccept i = true, ∃ hj : absoluteAccept j = true,
    letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp hi).2⟩
    letI : Fact (Irreducible (absoluteRational j)) := ⟨((absoluteAccept_spec j).mp hj).2⟩
    ∃ (eK : AdjoinRoot (absoluteRational i) ≃ₐ[ℚ] K)
      (eL : AdjoinRoot (absoluteRational j) ≃ₐ[ℚ] L.val) (c : Coeff)
      (f : AdjoinRoot (absoluteRational i) →ₐ[ℚ] AdjoinRoot (absoluteRational j))
      (ts : List (EquationCode (Fin C.m))),
      f (AdjoinRoot.root (absoluteRational i)) =
        Payload.value (AdjoinRoot.root (absoluteRational j)) c ∧
      (∀ x, eL (f x) = algebraMap K L.val (eK x)) ∧
      ts.map (decodeEquation (fun n => eK (coeffAt i hi n))) = ps ∧
      ts.map (decodeEquation (fun n => eL (f (coeffAt i hi n)))) =
        ps.map (MvPolynomial.map (algebraMap K L.val))

theorem finiteSeedTable_hit (C : SeedAtlas a n)
    (L : {F : IntermediateField K (AlgebraicClosure K) // FiniteDimensional K F}) :
    finiteSeedTable C L := by
  letI : FiniteDimensional K L.val := L.property
  letI : NumberField L.val := NumberField.of_module_finite K L.val
  exact hitTables (IsScalarTower.toAlgHom ℚ K L.val) (C.E.map (fun p => p.poly id))
#print axioms finiteSeedTable_hit
end Q473Plus.Effect.FiniteProof
