import Q473StrataPointsJ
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

def specializedBorder {k σ R : Type} [Field k] [CommRing R]
    (φ : R →+* k) (L : Ideal (MvPolynomial σ k)) (s : Finset (σ →₀ ℕ))
    (d : ↥s → σ → R) (a : ↥s → σ → ↥s → R) : Prop :=
  ∀ j : ↥s, ∀ t : σ, MvPolynomial.C (φ (d j t)) *
    (MvPolynomial.monomial j.val 1 * MvPolynomial.X t) -
    (∑ l : ↥s, MvPolynomial.C (φ (a j t l)) * MvPolynomial.monomial l.val 1) ∈ L

theorem specializedBorder.reduce {k σ R : Type} [Field k] [CommRing R] [Fintype σ]
    {φ : R →+* k} {L : Ideal (MvPolynomial σ k)} {s : Finset (σ →₀ ℕ)}
    {d : ↥s → σ → R} {a : ↥s → σ → ↥s → R}
    (h : specializedBorder φ L s d a) (hd : φ (∏ j, ∏ t, d j t) ≠ 0) :
    borderReductions L s := by
  classical
  intro j t
  have nz : φ (d j t) ≠ 0 := by
    intro hz
    apply hd
    simp only [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact Finset.prod_eq_zero (Finset.mem_univ t) hz
  refine ⟨fun l => (φ (d j t))⁻¹ * φ (a j t l),?_⟩
  have hh := L.mul_mem_left (MvPolynomial.C ((φ (d j t))⁻¹)) (h j t)
  rw [mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ nz, map_one,
      one_mul, Finset.mul_sum] at hh
  simpa only [map_mul, mul_assoc] using hh

theorem specializedBorderReady (x : I × Fin D) (a : LayerTables J x)
    {R : Type} [CommRing R]
    [Fintype (Option (J x.1 × Fin (x.2.val+1)))]
    (s : Finset (Option (J x.1 × Fin (x.2.val+1)) →₀ ℕ)) (hs : 0 ∈ s)
    (den : ↥s → Option (J x.1 × Fin (x.2.val+1)) → R)
    (num : ↥s → Option (J x.1 × Fin (x.2.val+1)) → ↥s → R)
    (tables : ∀ y : Fin (x.2.val+1) → AlgebraicClosure (F a.1),
      ∃ φ : R →+* AlgebraicClosure (F a.1), φ (∏ j, ∏ t, den j t) ≠ 0 ∧
        specializedBorder φ (Ideal.span (fibre_equations
          (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
          (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod y)) s den num) :
    Preparation (rootCheck entry (joinedRules J D (insideCheck J D e F cs f N z P rep) cross))
      good rank limit (.inr ⟨x,a⟩) := by
  apply borderReductionsZeroReady J D e F cs f N z P rep x a
  intro y
  obtain ⟨φ,hd,h⟩ := tables y
  exact ⟨s,hs,h.reduce hd⟩

#print axioms specializedBorderReady
end Q473Plus.Effect.FiniteProof.Leaf19
