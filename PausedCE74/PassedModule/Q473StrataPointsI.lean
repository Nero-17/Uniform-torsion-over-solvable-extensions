import Q473StrataPointsH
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

noncomputable def borderSpan {k σ : Type} [Field k] (I : Ideal (MvPolynomial σ k))
    (s : Finset (σ →₀ ℕ)) : Submodule k (MvPolynomial σ k ⧸ I) :=
  Submodule.span k (Set.range (fun j : ↥s =>
    Ideal.Quotient.mk I (MvPolynomial.monomial j.val 1)))

theorem borderSpanTop {k σ : Type} [Field k] (I : Ideal (MvPolynomial σ k))
    (s : Finset (σ →₀ ℕ)) (hs : 0 ∈ s)
    (border : ∀ j : ↥s, ∀ t : σ,
      Ideal.Quotient.mk I (MvPolynomial.monomial j.val 1) *
        Ideal.Quotient.mk I (MvPolynomial.X t) ∈ borderSpan I s) :
    borderSpan I s = ⊤ := by
  classical
  let q := Ideal.Quotient.mk I
  let M := borderSpan I s
  have one : (1 : MvPolynomial σ k ⧸ I) ∈ M := by
    have h : q (MvPolynomial.monomial 0 1) ∈ M :=
      Submodule.subset_span (Set.mem_range.mpr ⟨⟨0,hs⟩,rfl⟩)
    simpa [q, MvPolynomial.monomial_zero'] using h
  have step (t : σ) (a : MvPolynomial σ k ⧸ I) (ha : a ∈ M) :
      a * q (MvPolynomial.X t) ∈ M := by
    unfold M borderSpan at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j,rfl⟩ := ha
      exact border j t
    | zero => simpa using M.zero_mem
    | add a b _ _ ha hb => rw [add_mul]; exact M.add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact M.smul_mem c ha
  apply top_unique
  intro a haTop
  clear haTop
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  change q p ∈ M
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h := M.smul_mem c one
    have eq : c • (1 : MvPolynomial σ k ⧸ I) = q (MvPolynomial.C c) := by
      exact (Algebra.smul_def c (1 : MvPolynomial σ k ⧸ I)).trans (mul_one _)
    exact eq ▸ h
  | add p r hp hr => rw [map_add]; exact M.add_mem hp hr
  | mul_X p t hp => rw [map_mul]; exact step t _ hp

theorem borderZeroReady (x : I × Fin D) (a : LayerTables J x)
    (tables : ∀ y : Fin (x.2.val+1) → AlgebraicClosure (F a.1),
      let L := Ideal.span (fibre_equations
          (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
          (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod y)
      ∃ s : Finset (Option (J x.1 × Fin (x.2.val+1)) →₀ ℕ), 0 ∈ s ∧
        ∀ j : ↥s, ∀ t, Ideal.Quotient.mk L (MvPolynomial.monomial j.val 1) *
          Ideal.Quotient.mk L (MvPolynomial.X t) ∈ borderSpan L s) :
    Preparation (rootCheck entry (joinedRules J D (insideCheck J D e F cs f N z P rep) cross))
      good rank limit (.inr ⟨x,a⟩) := by
  classical
  apply standardSpanZeroReady J D e F cs f N z P rep x a
  intro y
  obtain ⟨s,hs,h⟩ := tables y
  let u := (Fintype.equivFin ↥s).symm
  refine ⟨Fintype.card ↥s, fun i => (u i).val,?_⟩
  have full := borderSpanTop _ s hs h
  unfold borderSpan at full
  apply top_unique
  rw [← full]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨u.symm j,by simp⟩

#print axioms borderZeroReady
end Q473Plus.Effect.FiniteProof.Leaf19
