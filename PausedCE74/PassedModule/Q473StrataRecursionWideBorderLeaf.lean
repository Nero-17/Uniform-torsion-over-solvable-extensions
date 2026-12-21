import Q473StrataRecursionWideNormalLeaf
import Q473StrataPointsJ

namespace Q473Plus.Effect.FiniteProof
open Leaf19 Extend19 Payload

private theorem spanRangeCoeffsNative20 {k M : Type} [Field k]
    [AddCommGroup M] [Module k M] {n : ℕ} (v : Fin n → M) :
    ∀ x ∈ Submodule.span k (Set.range v),
      ∃ c : Fin n → k, ∑ j, c j • v j = x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    simp [ite_smul]
  | zero => exact ⟨fun _ => 0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨c,rfl⟩ := ihx
    obtain ⟨d,rfl⟩ := ihy
    exact ⟨fun j => c j + d j, by simp only [add_smul, Finset.sum_add_distrib]⟩
  | smul a x _ ih =>
    obtain ⟨c,rfl⟩ := ih
    exact ⟨fun j => a * c j, by simp only [mul_smul, Finset.smul_sum]⟩

theorem recursionBorderNormal {k σ : Type} [Field k] (L : Ideal (MvPolynomial σ k))
    (s : Finset (σ →₀ ℕ)) (hs : 0 ∈ s) (red : borderReductions L s) :
    ∃ n : ℕ, ∃ std : Fin n → σ →₀ ℕ, ∀ q : MvPolynomial σ k,
      ∃ c : Fin n → k, q - (∑ j, MvPolynomial.C (c j) * MvPolynomial.monomial (std j) 1) ∈ L := by
  classical
  let e := (Fintype.equivFin ↥s).symm
  let std := fun j => (e j).val
  let v := fun j => Ideal.Quotient.mk L (MvPolynomial.monomial (std j) 1)
  have span : Submodule.span k (Set.range v) = ⊤ := by
    rw [← borderSpanTop L s hs red.closed]
    unfold borderSpan
    congr 1
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨e j,rfl⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨i,rfl⟩ := e.surjective j
      exact ⟨i,rfl⟩
  refine ⟨_,std,?_⟩
  intro q
  have mem : Ideal.Quotient.mk L q ∈ Submodule.span k (Set.range v) := by
    rw [span]
    trivial
  obtain ⟨c,hc⟩ := spanRangeCoeffsNative20 (k := k) v _ mem
  refine ⟨c,Ideal.Quotient.eq.mp ?_⟩
  rw [map_sum]
  refine hc.symm.trans ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  exact Algebra.smul_def (c j) (v j)

variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))

    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {entry : ℕ → Option (wideNode J D)}
    {cross : wideNode J D → Instruction (ℕ ⊕ wideNode J D) → ℕ → Bool}
    {good : ℕ ⊕ wideNode J D → Prop} {rank : ℕ ⊕ wideNode J D → ℕ × ℕ}

    {limit : ℕ × ℕ}

theorem recursionWideBorderLeaf (x : WidthKey I D) (a : wideTables J x)
    (cert : ∀ y : baseIndex x → AlgebraicClosure (F a.1),
      let L := Ideal.span (fibre_equations
        (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod y)
      L ≠ ⊤ → ∃ s : Finset (Option (pointIndex J x) →₀ ℕ), 0 ∈ s ∧ borderReductions L s) :
    Preparation (rootCheck entry (wideRules J D (wideInsideCheck J D eB eX F cs f N z P rep) cross))
      good rank limit (.inr ⟨x,a⟩) := by
  apply recursionWideNormalLeaf F J D cs f N eB eX z P rep x a
  intro y L proper
  obtain ⟨s,hs,red⟩ := cert y proper
  exact recursionBorderNormal L s hs red

#print axioms recursionWideBorderLeaf
end Q473Plus.Effect.FiniteProof
