import Q473Plus.Effect.TableScalars
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

theorem table_scalar_ratios {X : Scheme.{0}} [IsIntegral X] {J : Type} {U : J → X.Opens}
    (a : Transitions U) (hp : ∀ i, genericPoint X ∈ U i)
    (c : J → J → X.functionField)
    (hc : ∀ i j, X.presheaf.germ (U i ⊓ U j) (genericPoint X) ⟨hp i,hp j⟩ (a.val i j) = c i j)
    (j₀ i q : J) :
    let t := tableScalars c j₀ (table_nonzero a hp c hc j₀)
    (t i : X.functionField) / (t q : X.functionField) = c q i := by
  change c j₀ i / c j₀ q = c q i
  apply (div_eq_iff (table_nonzero a hp c hc j₀ q)).mpr
  apply generic_cancel a.line (U i) (a.triv i) (hp i)
  rw [mul_comm, mul_smul, table_frame a hp c hc q i, table_frame a hp c hc j₀ q,
    table_frame a hp c hc j₀ i]

end Q473Plus.Effect.Payload
