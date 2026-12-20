import SearchLeaf19Ready

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Extend19 Payload

theorem closedFibreDimLE {Ω K B I : Type} [Field K] [Field Ω] [Algebra K Ω]
    (E H : List (MvPolynomial (B ⊕ I) K))
    (g : MvPolynomial (B ⊕ I) K) (z : B → Ω) :
    ringKrullDim (MvPolynomial (Option I) Ω ⧸ Ideal.span (fibre_equations (E ++ H) g z)) ≤
    ringKrullDim (MvPolynomial (Option I) Ω ⧸ Ideal.span (fibre_equations E g z)) := by
  have sub : Ideal.span (fibre_equations E g z) ≤
      Ideal.span (fibre_equations (E ++ H) g z) := by
    apply Ideal.span_mono
    apply Set.insert_subset_insert
    exact Set.image_mono (fun p hp => List.mem_append.mpr (Or.inl hp))
  apply ringKrullDim_le_of_surjective (Ideal.Quotient.factor sub)
  intro y
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ p,rfl⟩

theorem closedDecodedZero {Ω K B I : Type} [Field K] [Field Ω] [Algebra K Ω]
    (enc : ℕ → K) (E H G : List (EquationCode (B ⊕ I))) (z : B → Ω)
    (dim : Ring.KrullDimLE 0 (MvPolynomial (Option I) Ω ⧸ Ideal.span
      (fibre_equations (E.map (decodeEquation enc)) (G.map (decodeEquation enc)).prod z))) :
    Ring.KrullDimLE 0 (MvPolynomial (Option I) Ω ⧸ Ideal.span
      (fibre_equations ((E ++ H).map (decodeEquation enc)) (G.map (decodeEquation enc)).prod z)) := by
  rw [List.map_append]
  exact Ring.krullDimLE_iff.mpr
    ((closedFibreDimLE (E.map (decodeEquation enc)) (H.map (decodeEquation enc))
      (G.map (decodeEquation enc)).prod z).trans (Ring.krullDimLE_iff.mp dim))

set_option maxHeartbeats 650000 in
theorem closedTableZero {I : Type} [DecidableEq I] (J : I → Type)
    [∀ i, DecidableEq (J i)] [∀ i, Encodable (J i)] [∀ i, Finite (J i)]
    (D : ℕ) (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (x : I × Fin D) (a : LayerTables J x)
    (H : List (EquationCode (Fin (x.2.val+1) ⊕ J x.1 × Fin (x.2.val+1))))
    (dim : tableZero J D F cs f N x a) :
    tableZero J D F cs f N x (a.1,a.2.1 ++ H,a.2.2) := by
  intro y
  exact closedDecodedZero (layerCoeff F cs f N a.1) a.2.1 H a.2.2 y (dim y)

#print axioms closedFibreDimLE
#print axioms closedTableZero
end Q473Plus.Effect.FiniteProof.Leaf19
