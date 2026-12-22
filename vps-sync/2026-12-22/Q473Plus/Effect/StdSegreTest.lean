import Q473Plus.Effect.SegreGraph
import Q473Plus.Effect.ConeQuery

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {t p n r : ℕ}

def segreTest (one : R) (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin n))
    (idx : Fin n ≃ TripleIndex r) : Query R (Fin p) :=
  let Z := fun i j k : Fin r =>
    (Formula.var (Sum.inl (idx.symm (i,j,k))) : Formula R (Fin n ⊕ Fin p))
  .all n (.imp ((coneQuery one g).recode Formula.coeff
    (Sum.elim (fun i => .var (.inr i)) (fun i => .var (.inl i.2))))
    (.atom (matrixAll one fun i => matrixAll one fun j => matrixAll one fun k =>
      matrixAll one fun a => matrixAll one fun b => matrixAll one fun l =>
        .zero (.sub (.mul (Z i j k) (.mul (Z a b l) (Z a b l)))
          (.mul (.mul (Z i b l) (Z a j l)) (Z a b k))))))

set_option maxHeartbeats 1000000 in
theorem segreTest_spec [IsAlgClosed Ω] (c : R → k) (one : R)
    (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin n))
    (idx : Fin n ≃ TripleIndex r) (x : Fin p → Ω) :
    holds c (segreTest one g idx) x ↔
      ∀ z ∈ zeroLocus Ω (coneIdeal c g x),
        let Z := fun i j k : Fin r => z (0,idx.symm (i,j,k))
        ∀ i j k a b l, Z i j k * Z a b l ^ 2 = Z i b l * Z a j l * Z a b k := by
  let test := fun z : Fin 1 × Fin n → Ω =>
    let Z := fun i j k : Fin r => z (0,idx.symm (i,j,k))
    ∀ i j k a b l, Z i j k * Z a b l ^ 2 = Z i b l * Z a j l * Z a b k
  have vectors : (∀ z ∈ zeroLocus Ω (coneIdeal c g x), test z) ↔
      ∀ v : Fin n → Ω, (fun j : Fin 1 × Fin n => v j.2) ∈ zeroLocus Ω (coneIdeal c g x) →
        test (fun j => v j.2) := by
    constructor
    · exact fun h _ hv => h _ hv
    intro h z hz
    have ez : (fun j : Fin 1 × Fin n => z (0,j.2)) = z := by
      funext j
      rw [← show j.1 = 0 from Subsingleton.elim _ _]
    have hv := h (fun j => z (0,j))
    rw [ez] at hv
    exact hv hz
  change holds c (segreTest one g idx) x ↔ ∀ z ∈ zeroLocus Ω (coneIdeal c g x), test z
  rw [vectors,segreTest]
  try dsimp only
  rw [holds]
  apply forall_congr'
  intro v
  rw [holds, Query.recode_spec c c _ _ _ (by intro b; simp [Formula.poly]), holds]
  have e : (fun i : Fin p ⊕ Fin 1 × Fin n => aeval (Sum.elim v x)
      (((Sum.elim (fun b => Formula.var (Sum.inr b))
        (fun b : Fin 1 × Fin n => Formula.var (Sum.inl b.2))) i).poly c)) =
      Sum.elim x (fun i : Fin 1 × Fin n => v i.2) := by
    funext i
    cases i <;> simp [Formula.poly]
  rw [e, coneQuery_spec]
  simp only [matrixAll_spec]
  simp [Test.holds, Formula.poly, test, pow_two, sub_eq_zero]

end Q473Plus.Effect.Atlas.Query


