import Q473Plus.Effect.ConeQuery

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {l p r t : ℕ}

def chartRelation (one : R) (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (mon : Fin t → Formula R (Fin r)) (u : Fin t → Formula R I) (j : Fin p → I) :
    Query R I :=
  .all r (.imp ((coneQuery one a).recode Formula.coeff
    (Sum.elim (fun i => .var (.inr (j i))) (fun i => .var (.inl i.2))))
    (.atom (.zero (matrixSum one fun i =>
      .mul ((u i).relabel Sum.inr) ((mon i).relabel Sum.inl)))))

set_option maxHeartbeats 1000000 in
theorem chartRelation_spec [IsAlgClosed Ω] (c : R → k) (one : R)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (mon : Fin t → Formula R (Fin r)) (u : Fin t → Formula R I) (j : Fin p → I)
    (x : I → Ω) :
    holds c (chartRelation one a mon u j) x ↔
      (∑ i, aeval x ((u i).poly c) •
        MvPolynomial.rename (fun z => ((0 : Fin 1),z)) ((mon i).poly (algebraMap k Ω ∘ c))) ∈
          coneIdeal c a (x ∘ j) := by
  let D := coneIdeal c a (x ∘ j)
  let P := ∑ i, aeval x ((u i).poly c) •
    MvPolynomial.rename (fun z => ((0 : Fin 1),z)) ((mon i).poly (algebraMap k Ω ∘ c))
  have test (v : Fin r → Ω) (b : Formula R (Fin r)) :
      aeval (fun i : Fin 1 × Fin r => v i.2)
        (MvPolynomial.rename (fun z => ((0 : Fin 1),z)) (b.poly (algebraMap k Ω ∘ c))) =
        aeval v (b.poly c) := by
    induction b <;> simp_all [Formula.poly]
  have ev (v : Fin r → Ω) :
      aeval (fun i : Fin 1 × Fin r => v i.2) P =
        ∑ i, aeval x ((u i).poly c) * aeval v ((mon i).poly c) := by
    simp only [P,map_sum,map_smul,test,smul_eq_mul]
  have mem : P ∈ D ↔ ∀ v : Fin r → Ω, (fun i : Fin 1 × Fin r => v i.2) ∈
      zeroLocus Ω D → aeval (fun i : Fin 1 × Fin r => v i.2) P = 0 := by
    constructor
    · exact fun h v hv => (mem_zeroLocus_iff.mp hv) P h
    intro h
    have rad : D.IsRadical := coneIdeal_radical c a (x ∘ j)
    apply rad
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω)]
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    have ez : (fun i : Fin 1 × Fin r => z (0,i.2)) = z := by
      funext i
      rw [← show i.1 = 0 from Subsingleton.elim _ _]
    have hv := h (fun i => z (0,i))
    rw [ez] at hv
    exact hv hz
  change holds c (chartRelation one a mon u j) x ↔ P ∈ D
  rw [mem,chartRelation,holds]
  apply forall_congr'
  intro v
  rw [holds,Query.recode_spec c c _ _ _ (by intro b; simp [Formula.poly]),
    holds,Test.holds,matrixSum_spec,ev]
  have e : (fun i : Fin p ⊕ Fin 1 × Fin r => aeval (Sum.elim v x)
      (((Sum.elim (fun b => Formula.var (Sum.inr (j b)))
        (fun b : Fin 1 × Fin r => Formula.var (Sum.inl b.2))) i).poly c)) =
      Sum.elim (x ∘ j) (fun i : Fin 1 × Fin r => v i.2) := by
    funext i
    cases i <;> simp [Formula.poly]
  rw [e,coneQuery_spec]
  simp [D,Formula.poly,Formula.eval_relabel,Function.comp_def]

end Q473Plus.Effect.Atlas.Query

