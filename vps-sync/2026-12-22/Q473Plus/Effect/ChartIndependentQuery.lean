import Q473Plus.Effect.ChartRelation
import Q473Plus.Effect.ChartDegreeRelations
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {a p l q r d : ℕ}

def chartWeights (one : R) (pick : Fin q → Fin a) (i : Fin a) :
    Formula R (Fin q ⊕ Fin p) :=
  matrixSum one fun j => if pick j = i then .var (.inl j) else .sub (.coeff one) (.coeff one)

def chartIndependent (one : R) (aX : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (mon : Fin a → Formula R (Fin r)) (pick : Fin q → Fin a) : Query R (Fin p) :=
  .all q (.imp (chartRelation one aX mon (chartWeights one pick) Sum.inr)
    (.atom (matrixAll one fun j : Fin q => .zero (.var (.inl j)))))

theorem chartIndependent_spec (c : R → k) (one : R)
    (aX : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (mon : Fin a → Formula R (Fin r)) (pick : Fin q → Fin a) (x : Fin p → Ω)
    (L : (Fin a → Ω) ≃ₗ[Ω] ↥(homogeneousSubmodule (Fin 1 × Fin r) Ω d))
    (basis : ∀ i, MvPolynomial.rename (fun j => ((0 : Fin 1), j))
      ((mon i).poly (algebraMap k Ω ∘ c)) = (L (Pi.single i 1)).val) :
    holds c (chartIndependent one aX mon pick) x ↔
      LinearIndependent Ω (fun j =>
        (degreeRelations L (coneIdeal c aX x)).mkQ (Pi.single (pick j) 1)) := by
  let D := degreeRelations L (coneIdeal c aX x)
  rw [chartIndependent,holds,Fintype.linearIndependent_iff]
  apply forall_congr'
  intro u
  rw [holds,chartRelation_spec,holds,matrixAll_spec]
  have hw (i : Fin a) : aeval (Sum.elim u x) ((chartWeights one pick i).poly c) =
      (∑ j, u j • (Pi.single (pick j) 1 : Fin a → Ω)) i := by
    rw [chartWeights,matrixSum_spec,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : pick j = i <;> simp [h,Formula.poly,Pi.single_apply,eq_comm]
  let v := ∑ j, u j • (Pi.single (pick j) 1 : Fin a → Ω)
  have expand : ∑ i, v i • (L (Pi.single i 1)).val = (L v).val := by
    have e : ∑ i, v i • (Pi.single i 1 : Fin a → Ω) = v := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [← e,map_sum]
    simp [map_smul]
  simp only [hw,basis,Test.holds,Formula.poly,aeval_X,Sum.elim_inl]
  change ((∑ i, v i • (L (Pi.single i 1)).val) ∈ coneIdeal c aX x → ∀ i, u i = 0) ↔
    ((∑ j, u j • D.mkQ (Pi.single (pick j) 1)) = 0 → ∀ i, u i = 0)
  have hv : ∑ j, u j • D.mkQ (Pi.single (pick j) 1) = D.mkQ v := by
    simp only [v,map_sum,map_smul]
  rw [expand,hv]
  have hz : D.mkQ v = 0 ↔ v ∈ D := Submodule.Quotient.mk_eq_zero D
  rw [hz]
  rfl
end Q473Plus.Effect.Atlas.Query

