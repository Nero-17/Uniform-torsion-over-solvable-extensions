import Q473StrataPointsL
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

theorem principalEquationUnit {k σ : Type} [Field k] (L : Ideal (MvPolynomial σ k))
    (d : k) (u : MvPolynomial σ k) (eq : u * MvPolynomial.C d - 1 ∈ L)
    (hd : d = 0) : (1 : MvPolynomial σ k) ∈ L := by
  simpa [hd] using L.neg_mem eq

theorem principalEquationEmptyDimension {k σ : Type} [Field k]
    (L : Ideal (MvPolynomial σ k)) (d : k) (u : MvPolynomial σ k)
    (eq : u * MvPolynomial.C d - 1 ∈ L) (hd : d = 0) :
    Ring.KrullDimLE 0 (MvPolynomial σ k ⧸ L) := by
  have h := principalEquationUnit L d u eq hd
  rw [Ideal.eq_top_of_isUnit_mem L h isUnit_one]
  infer_instance

theorem principalEquationReady (x : I × Fin D) (a : LayerTables J x)
    {R : Type} [CommRing R]
    [Fintype (Option (J x.1 × Fin (x.2.val+1)))]
    (s : Finset (Option (J x.1 × Fin (x.2.val+1)) →₀ ℕ)) (hs : 0 ∈ s)
    (den : ↥s → Option (J x.1 × Fin (x.2.val+1)) → R)
    (num : ↥s → Option (J x.1 × Fin (x.2.val+1)) → ↥s → R)
    (tables : ∀ y : Fin (x.2.val+1) → AlgebraicClosure (F a.1),
      let L := Ideal.span (fibre_equations
          (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
          (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod y)
      ∃ φ : R →+* AlgebraicClosure (F a.1),
        (∃ u, u * MvPolynomial.C (φ (∏ j, ∏ t, den j t)) - 1 ∈ L) ∧
        (φ (∏ j, ∏ t, den j t) ≠ 0 → specializedBorder φ L s den num)) :
    Preparation (rootCheck entry (joinedRules J D (insideCheck J D e F cs f N z P rep) cross))
      good rank limit (.inr ⟨x,a⟩) := by
  apply principalOpenBorderReady J D e F cs f N z P rep x a s hs den num
  intro y
  obtain ⟨φ,⟨u,eq⟩,hin⟩ := tables y
  exact ⟨φ,principalEquationUnit _ _ u eq,hin⟩

#print axioms principalEquationReady
end Q473Plus.Effect.FiniteProof.Leaf19
