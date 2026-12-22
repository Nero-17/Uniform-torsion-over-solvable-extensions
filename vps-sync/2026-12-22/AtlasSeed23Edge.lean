import AtlasSeed23Prefix
import CommonSpecialize

namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query MvPolynomial

variable {K Ω β ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (width : ℕ → ℕ) (slots : ∀ j, PrefixSlots β ι j ≃ Fin (width j))

def seed23Tail (j : ℕ) : PrefixSlots β ι j → PrefixSlots β ι (j+1) :=
  Sum.map id (fun v => (v.1.succ,v.2))

def seed23Forget (j : ℕ) : Fin (width j) → Fin (width (j+1)) :=
  slots (j+1) ∘ seed23Tail j ∘ (slots j).symm

def seed23Edge (j : ℕ) : Query K (Fin (width (j+1)) ⊕ Fin (width j)) :=
  vanishes (List.ofFn (fun i : Fin (width j) =>
    Formula.sub (.var (.inr i)) (.var (.inl (seed23Forget width slots j i)))))

theorem seed23Edge_spec (j : ℕ) (y : Fin (width (j+1)) → Ω) (x : Fin (width j) → Ω) :
    holds id (seed23Edge (K := K) width slots j) (Sum.elim y x) ↔
      x = y ∘ seed23Forget width slots j := by
  have aux {I : Type} (ps : List (Formula K I)) (z : I → Ω) :
      holds id (vanishes ps) z ↔ ∀ p ∈ ps, aeval z (p.poly id) = 0 := by
    induction ps <;> simp_all [vanishes, holds, Test.holds, Formula.poly]
  simp [seed23Edge, aux, List.mem_ofFn, Formula.poly, sub_eq_zero, funext_iff]

theorem seed23Edge_unique (j : ℕ) (y : Fin (width (j+1)) → Ω) :
    ∃! x, holds id (seed23Edge (K := K) width slots j) (Sum.elim y x) := by
  refine ⟨y ∘ seed23Forget width slots j, ?_, ?_⟩
  · exact (seed23Edge_spec width slots j y _).mpr rfl
  · exact fun x hx => (seed23Edge_spec width slots j y x).mp hx

theorem seed23Edge_insertHead (j : ℕ) {w : ℕ} (e : RowSlots β ι j ≃ Fin w)
    (v : Fin w → Ω) :
    holds id (seed23Edge (K := K) width slots j)
      (Sum.elim ((v ∘ insertHead e) ∘ (slots (j+1)).symm)
        ((v ∘ (fun t => e (.inl t))) ∘ (slots j).symm)) := by
  apply (seed23Edge_spec width slots j _ _).mpr
  funext i
  simp only [seed23Forget, Function.comp_apply, Equiv.symm_apply_apply]
  cases (slots j).symm i with
  | inl b => rfl
  | inr v' => simp [seed23Tail,insertHead]

#print axioms seed23Edge_spec
#print axioms seed23Edge_unique
#print axioms seed23Edge_insertHead
end Q473Plus.Effect.FiniteProof.Project19
