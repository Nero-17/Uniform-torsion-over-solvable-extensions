import Q473Plus.Effect.TableScalars
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

theorem table_transfer {X : Scheme.{0}} [IsIntegral X] {J : Type} {U : J → X.Opens}
    (a : Transitions U) (hp : ∀ i, genericPoint X ∈ U i)
    (c : J → J → X.functionField)
    (hc : ∀ i j, X.presheaf.germ (U i ⊓ U j) (genericPoint X) ⟨hp i,hp j⟩ (a.val i j) = c i j)
    (j₀ : J) (h u : J → X.functionFieldˣ)
    (norm : ∀ i k,
      chartFactor h u (0,1) i • a.line.presheaf.germ _ _ (hp i) (frameOfIso a.line (U i) (a.triv i)) =
      chartFactor h u (0,1) k • a.line.presheaf.germ _ _ (hp k) (frameOfIso a.line (U k) (a.triv k)))
    (i q : J) :
    let t := tableScalars c j₀ (table_nonzero a hp c hc j₀)
    (u i : X.functionField) / (u q : X.functionField) = (t i : X.functionField) / (t q : X.functionField) := by
  let t := tableScalars c j₀ (table_nonzero a hp c hc j₀)
  have eq := table_normalization a hp c hc j₀ h q i
  have hu := norm i q
  simp only [chartFactor, zpow_zero, zpow_one, one_mul] at hu eq
  apply (div_eq_div_iff (u q).ne_zero (t q).ne_zero).mpr
  apply generic_cancel a.line (U i) (a.triv i) (hp i)
  rw [mul_comm, mul_smul, hu, smul_comm, eq, mul_smul, smul_comm]

end Q473Plus.Effect.Payload
