import Q473StrataPointsK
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

theorem specializedBorderOrEmpty {k σ R : Type} [Field k] [CommRing R] [Fintype σ]
    {L : Ideal (MvPolynomial σ k)} {s : Finset (σ →₀ ℕ)}
    (d : ↥s → σ → R) (a : ↥s → σ → ↥s → R)
    (φ : R →+* k)
    (outside : φ (∏ j, ∏ t, d j t) = 0 → (1 : MvPolynomial σ k) ∈ L)
    (inside : φ (∏ j, ∏ t, d j t) ≠ 0 → specializedBorder φ L s d a) :
    borderReductions L s := by
  classical
  by_cases hd : φ (∏ j, ∏ t, d j t) = 0
  · intro j t
    refine ⟨fun _ => 0,?_⟩
    have hall : ∀ p : MvPolynomial σ k, p ∈ L := by
      intro p
      simpa only [mul_one] using L.mul_mem_left p (outside hd)
    exact hall _
  · exact (inside hd).reduce hd

theorem principalOpenBorderReady (x : I × Fin D) (a : LayerTables J x)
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
        (φ (∏ j, ∏ t, den j t) = 0 → 1 ∈ L) ∧
        (φ (∏ j, ∏ t, den j t) ≠ 0 → specializedBorder φ L s den num)) :
    Preparation (rootCheck entry (joinedRules J D (insideCheck J D e F cs f N z P rep) cross))
      good rank limit (.inr ⟨x,a⟩) := by
  apply borderReductionsZeroReady J D e F cs f N z P rep x a
  intro y
  obtain ⟨φ,hout,hin⟩ := tables y
  exact ⟨s,hs,specializedBorderOrEmpty den num φ hout hin⟩

#print axioms principalOpenBorderReady
end Q473Plus.Effect.FiniteProof.Leaf19
