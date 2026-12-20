import Q473Plus.Effect.FractionWitness
namespace Q473Plus.Effect.Payload
open Atlas
variable {K J : Type} [Field K] [Fintype J]
  [Encodable K] {l n m : ℕ} (test : Formula K (Fin n) → Bool)
  (B T : J → FractionPair K n) (X : Fin l → FractionPair K n)
  (G : J → Fin m → FractionPair K n)
  (e b c : ℕ) (s : ℕ × (J → ℕ)) (W : J → ℕ × (J → ℕ)) (inv : J → ℕ)
  (U : Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → K)

theorem fractionWitness_five23 :
    fractionWitness test B T X G e b c s W inv U = true ↔
    let a := fractionTuple test G s
    let w := fun j => fractionTuple test G (W j)
    0 < e ∧ tupleNonzeroTest test B T (-1,e) a = true ∧
      (∀ j, tupleCoordinateTest test B T (b,-1) (w j) = true) ∧
      sectionInverseCheck test w (fun j => chartEnumCode (G j) (inv j)) = true ∧
      sectionSumCheck test e b c X a.1 (fun j => (w j).1) U = true := by
  unfold fractionWitness
  simp only [decide_eq_true_eq]

variable {r : ℕ} (numbering : Fin r ≃ J)

theorem numberedAll23 (p : J → Bool) :
    ((List.finRange r).map numbering).all p = true ↔ ∀ j, p j = true := by
  rw [List.all_eq_true]
  constructor
  · intro h j
    exact h j (List.mem_map.mpr ⟨numbering.symm j, by simp, numbering.apply_symm_apply j⟩)
  · exact fun h j _ => h j

def fractionWitnessList23 : Bool :=
  let a := fractionTuple test G s
  let w := fun j => fractionTuple test G (W j)
  decide (0 < e) && (tupleNonzeroTest test B T (-1,e) a &&
    (((List.finRange r).map numbering).all (fun j => tupleCoordinateTest test B T (b,-1) (w j)) &&
    (sectionInverseCheck test w (fun j => chartEnumCode (G j) (inv j)) &&
      sectionSumCheck test e b c X a.1 (fun j => (w j).1) U)))

theorem fractionWitness_list23 :
    fractionWitness test B T X G e b c s W inv U =
      fractionWitnessList23 test B T X G e b c s W inv U numbering := by
  apply Bool.eq_iff_iff.mpr
  rw [fractionWitness_five23]
  unfold fractionWitnessList23
  simp only [Bool.and_eq_true, decide_eq_true_eq, numberedAll23]

#print axioms fractionWitness_list23
end Q473Plus.Effect.Payload
