import CommonQuotient

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query MvPolynomial

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
  [Algebra L Ω] [IsScalarTower K L Ω] {c m n : ℕ}

noncomputable def graphCoordinate {b : ℕ} (E : List (Formula L (Fin b)))
    (i : Fin b) : affineEquations E :=
  Ideal.Quotient.mkₐ L (equationIdeal E) (MvPolynomial.X i)

theorem graphCoordinate_data {b : ℕ} (E : List (Formula L (Fin b))) :
    Algebra.adjoin L (Set.range (graphCoordinate E)) = ⊤ ∧ relations (graphCoordinate E) E := by
  have eq : aeval (R := L) (graphCoordinate E) = Ideal.Quotient.mkₐ L (equationIdeal E) := by
    ext i : 1
    exact aeval_X (graphCoordinate E) i
  constructor
  · rw [Algebra.adjoin_range_eq_range_aeval, eq]
    apply top_unique
    intro z _
    exact Ideal.Quotient.mkₐ_surjective L _ z
  · unfold relations
    rw [eq]
    exact Ideal.Quotient.mkₐ_ker L (equationIdeal E)

set_option maxHeartbeats 2500000 in
theorem mapsToTarget_of_quotient (z : Fin c → L)
    (E : List (Formula K (Fin n ⊕ Fin c))) (F : List (Formula K (Fin m ⊕ Fin c)))
    (G : Fin n → Formula K (Fin m ⊕ Fin c))
    (σ : affineEquations (E.map (specializeGraphParameter z)) →ₐ[L]
      affineEquations (F.map (specializeGraphParameter z)))
    (rep : ∀ i, σ (graphCoordinate (E.map (specializeGraphParameter z)) i) =
      chartExpression (graphCoordinate (F.map (specializeGraphParameter z)))
        (specializeGraphParameter z (G i))) :
    mapsToTarget (vanishes E) (vanishes F) (graphEqs G) (algebraMap L Ω ∘ z) := by
  intro x hx
  obtain ⟨full, rel⟩ := graphCoordinate_data (E.map (specializeGraphParameter z))
  obtain ⟨span, src⟩ := graphCoordinate_data (F.map (specializeGraphParameter z))
  obtain ⟨u, hu⟩ := (algebra_assignment _ span _ src x).mp ((vanishes_spec z x F).mp hx)
  refine ⟨fun i => u (σ (graphCoordinate (E.map (specializeGraphParameter z)) i)),
    (vanishes_spec z _ E).mpr ?_, (graphEqs_spec z x _ G).mpr ?_⟩
  · exact (algebra_assignment _ full _ rel _).mpr ⟨u.comp σ, fun _ => rfl⟩
  · intro i
    rw [rep, ring_expression_map, funext hu]

#print axioms mapsToTarget_of_quotient
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
