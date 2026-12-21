import Q473StrataPointsG
import CommonScopedReady

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload
variable {I : Type} [DecidableEq I] (J : I → Type) [∀ i, DecidableEq (J i)] [∀ i, Encodable (J i)]
    [∀ i, Finite (J i)] (D : ℕ) {r : I × Fin D → ℕ}
    (e : ∀ x : I × Fin D, J x.1 × Fin (x.2.val+1) ≃ Fin (r x))
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    [DecidableEq (LayerNode J D)] [Encodable (LayerNode J D)]
    {entry : ℕ → Option (LayerNode J D)}
    {cross : LayerNode J D → Instruction (ℕ ⊕ LayerNode J D) → ℕ → Bool}
    {good : ℕ ⊕ LayerNode J D → Prop} {rank : ℕ ⊕ LayerNode J D → ℕ × ℕ}
    {limit : ℕ × ℕ}

private theorem chartSpanNormal {k σ : Type} [Field k] (I : Ideal (MvPolynomial σ k))
    (n : ℕ) (std : Fin n → σ →₀ ℕ)
    (span : Submodule.span k (Set.range (fun j => Ideal.Quotient.mk I
      (MvPolynomial.monomial (std j) 1))) = ⊤) (p : MvPolynomial σ k) :
    ∃ c : Fin n → k, p - (∑ j, MvPolynomial.C (c j) *
      MvPolynomial.monomial (std j) 1) ∈ I := by
  classical
  let v := fun j => Ideal.Quotient.mk I (MvPolynomial.monomial (std j) 1)
  have mem : Ideal.Quotient.mk I p ∈ Submodule.span k (Set.range v) := by
    change Ideal.Quotient.mk I p ∈ Submodule.span k
      (Set.range (fun j => Ideal.Quotient.mk I (MvPolynomial.monomial (std j) 1)))
    rw [span]
    trivial
  have rep : ∀ y ∈ Submodule.span k (Set.range v),
      ∃ c : Fin n → k, y = ∑ j, c j • v j := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      refine ⟨fun l => if l = j then 1 else 0,?_⟩
      simp [ite_smul]
    | zero => exact ⟨fun _ => 0,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c,rfl⟩ := ha
      obtain ⟨d,rfl⟩ := hb
      exact ⟨fun j => c j + d j,by simp [add_smul,Finset.sum_add_distrib]⟩
    | smul a b _ hb =>
      obtain ⟨c,rfl⟩ := hb
      exact ⟨fun j => a * c j,by simp [Finset.smul_sum,mul_smul]⟩
  obtain ⟨c,hc⟩ := rep _ mem
  refine ⟨c,Ideal.Quotient.eq.mp ?_⟩
  rw [hc,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  exact Algebra.smul_def (c j) (Ideal.Quotient.mk I (MvPolynomial.monomial (std j) 1))

theorem standardSpanZeroReady (x : I × Fin D) (a : LayerTables J x)
    (cover : ∀ y : Fin (x.2.val+1) → AlgebraicClosure (F a.1),
      ∃ n : ℕ, ∃ std : Fin n → Option (J x.1 × Fin (x.2.val+1)) →₀ ℕ,
      Submodule.span (AlgebraicClosure (F a.1)) (Set.range (fun j =>
        Ideal.Quotient.mk (Ideal.span (fibre_equations
          (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
          (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod y))
          (MvPolynomial.monomial (std j) 1))) = ⊤) :
    Preparation (rootCheck entry (joinedRules J D (insideCheck J D e F cs f N z P rep) cross))
      good rank limit (.inr ⟨x,a⟩) := by
  apply normalFormZeroReady J D e F cs f N z P rep x a
  intro y
  obtain ⟨n,std,h⟩ := cover y
  exact ⟨n,std,chartSpanNormal _ n std h⟩

#print axioms standardSpanZeroReady
end Q473Plus.Effect.FiniteProof.Leaf19


