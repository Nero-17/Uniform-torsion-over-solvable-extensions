import SearchRootEncoded
import SearchRootScalars
namespace Q473Plus.Effect.FiniteProof
open SearchProgramRoot Extend19
variable {I : Type} [Encodable I] (J : I → Type)
  (E : ∀ i, List (EquationCode (J i))) (D : ℕ)

abbrev InputNode := Σ x : I × Fin D, RootTables J x

def inputChoice : I × Fin D → InputNode J D :=
  tableChoice J (fun i => (E i).map liftEquation) scalarProduct scalarNat scalarSign

def inputEntry : ℕ → Option (InputNode J D) :=
  nativeEntry (inputChoice J E D)

theorem inputInitial (good : InputNode J D → Prop)
    (hg : ∀ x, good (inputChoice J E D x)) (i : I) (j : Fin D) :
    ∃ b, inputEntry J E D (label (i,j)) = some b ∧ good b :=
  nativeInitial _ good hg i j

theorem inputEqn {K : Type} [Field K] [CharZero K] [∀ i, Finite (J i)]
    [∀ i, DecidableEq (J i)] (c : ℕ → K)
    (n : ℕ) (b : InputNode J D) (hb : inputEntry J E D n = some b) (m : ℕ)
    (h : nativeRootOccurs (fun i => (E i).map (decodeEquation c)) D
      (rootTableOccurs (D := D) J (scalarValue c)) (.inl n) m) :
    rootTableOccurs J (scalarValue c) b m := by
  apply encodedEqn J (fun i => (E i).map liftEquation) (scalarValue c)
    scalarProduct scalarNat scalarSign (scalarProduct_ok c) (scalarNat_ok c) (scalarSign_ok c)
    n b hb m
  simpa only [List.map_map,Function.comp_def,liftEquation_ok] using h

#print axioms inputEqn
end Q473Plus.Effect.FiniteProof
