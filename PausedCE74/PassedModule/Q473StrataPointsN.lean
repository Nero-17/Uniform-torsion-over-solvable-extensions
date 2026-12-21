import Q473StrataPointsM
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

theorem fibrePrincipalGenerator {Ω K B V : Type} [Field K] [Field Ω] [Algebra K Ω]
    (E : List (MvPolynomial (B ⊕ V) K)) (g : MvPolynomial (B ⊕ V) K)
    (y : B → Ω) (d : Ω) (v : MvPolynomial (Option V) Ω)
    (factor : specialise y g = v * MvPolynomial.C d) :
    ∃ u, u * MvPolynomial.C d - 1 ∈ Ideal.span (fibre_equations E g y) := by
  refine ⟨MvPolynomial.X none * v,?_⟩
  rw [mul_assoc, ← factor]
  apply Ideal.subset_span
  exact Set.mem_insert _ _

theorem fibrePrincipalReady (x : I × Fin D) (a : LayerTables J x)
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
        (∃ v, specialise y (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod = v * MvPolynomial.C (φ (∏ j, ∏ t, den j t))) ∧
        (φ (∏ j, ∏ t, den j t) ≠ 0 → specializedBorder φ L s den num)) :
    Preparation (rootCheck entry (joinedRules J D (insideCheck J D e F cs f N z P rep) cross))
      good rank limit (.inr ⟨x,a⟩) := by
  apply principalEquationReady J D e F cs f N z P rep x a s hs den num
  intro y
  obtain ⟨φ,⟨u,eq⟩,hin⟩ := tables y
  exact ⟨φ,fibrePrincipalGenerator _ _ y _ u eq,hin⟩

#print axioms fibrePrincipalReady
end Q473Plus.Effect.FiniteProof.Leaf19

