import Q473StrataPointsI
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

def borderReductions {k σ : Type} [Field k] (L : Ideal (MvPolynomial σ k))
    (s : Finset (σ →₀ ℕ)) : Prop :=
  ∀ j : ↥s, ∀ t : σ, ∃ c : ↥s → k,
    MvPolynomial.monomial j.val 1 * MvPolynomial.X t -
      (∑ l : ↥s, MvPolynomial.C (c l) * MvPolynomial.monomial l.val 1) ∈ L

theorem borderReductions.closed {k σ : Type} [Field k] {L : Ideal (MvPolynomial σ k)}
    {s : Finset (σ →₀ ℕ)} (h : borderReductions L s) (j : ↥s) (t : σ) :
    Ideal.Quotient.mk L (MvPolynomial.monomial j.val 1) *
      Ideal.Quotient.mk L (MvPolynomial.X t) ∈ borderSpan L s := by
  obtain ⟨c,hc⟩ := h j t
  rw [← map_mul, Ideal.Quotient.eq.mpr hc, map_sum]
  apply Submodule.sum_mem
  intro l _
  rw [map_mul]
  have hv : Ideal.Quotient.mk L (MvPolynomial.monomial l.val 1) ∈ borderSpan L s := by
    unfold borderSpan
    exact Submodule.subset_span ⟨l,rfl⟩
  have hm := (borderSpan L s).smul_mem (c l) hv
  have he : c l • Ideal.Quotient.mk L (MvPolynomial.monomial l.val 1) =
      Ideal.Quotient.mk L (MvPolynomial.C (c l)) *
        Ideal.Quotient.mk L (MvPolynomial.monomial l.val 1) :=
    Algebra.smul_def (c l) (Ideal.Quotient.mk L (MvPolynomial.monomial l.val 1))
  exact he ▸ hm

theorem borderReductionsZeroReady (x : I × Fin D) (a : LayerTables J x)
    (tables : ∀ y : Fin (x.2.val+1) → AlgebraicClosure (F a.1),
      ∃ s : Finset (Option (J x.1 × Fin (x.2.val+1)) →₀ ℕ), 0 ∈ s ∧
        borderReductions (Ideal.span (fibre_equations
          (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
          (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod y)) s) :
    Preparation (rootCheck entry (joinedRules J D (insideCheck J D e F cs f N z P rep) cross))
      good rank limit (.inr ⟨x,a⟩) := by
  apply borderZeroReady J D e F cs f N z P rep x a
  intro y
  obtain ⟨s,hs,h⟩ := tables y
  exact ⟨s,hs,h.closed⟩

#print axioms borderReductionsZeroReady
end Q473Plus.Effect.FiniteProof.Leaf19

