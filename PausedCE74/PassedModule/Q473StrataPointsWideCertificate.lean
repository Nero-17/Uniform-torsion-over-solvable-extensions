import SearchLeaf19Ready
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

theorem normalFormSurjectionWide {k σ : Type} [Field k] [Finite σ] (I : Ideal (MvPolynomial σ k))
    (n : ℕ) (std : Fin n → σ →₀ ℕ)
    (normal : ∀ p : MvPolynomial σ k, ∃ c : Fin n → k,
      p - (∑ j, MvPolynomial.C (c j) * MvPolynomial.monomial (std j) 1) ∈ I) :
    ∃ f : (Fin n → k) →ₗ[k] (MvPolynomial σ k ⧸ I), Function.Surjective f := by
  classical
  letI := Fintype.ofFinite σ
  let L : (Fin n → k) →ₗ[k] (MvPolynomial σ k ⧸ I) :=
    { toFun := fun c => ∑ j, c j • Ideal.Quotient.mk I (MvPolynomial.monomial (std j) 1)
      map_add' := by
        intro c d
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        simp [Finset.smul_sum, mul_smul] }
  have surj : Function.Surjective L := by
    intro y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c,hc⟩ := normal p
    refine ⟨c,?_⟩
    have eq := Ideal.Quotient.eq.mpr hc
    rw [eq, map_sum]
    change (∑ j, c j • Ideal.Quotient.mk I (MvPolynomial.monomial (std j) 1)) = _
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    exact Algebra.smul_def (c j) (Ideal.Quotient.mk I (MvPolynomial.monomial (std j) 1))
  exact ⟨L,surj⟩
#print axioms normalFormSurjectionWide
end Q473Plus.Effect.FiniteProof.Leaf19
