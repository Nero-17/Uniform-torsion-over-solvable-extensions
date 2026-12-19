import Q473.ModelBridge.OrderModule

/-! Rationalizing the action transported by an isogeny. -/

open scoped TensorProduct
namespace Q473.Division
open Q473.ModelBridge

/-- The reverse conjugation gives a unital evaluation of the target in
the source number field. Thus the target rationalization is nonzero,
and the extension of forward conjugation from the order is injective. -/
theorem cm_rationalization {O R E : Type} [Ring O] [Ring R] [Field E] [NumberField E]
    (ι : O →+* E) (hi : Function.Injective ι)
    (den : ∀ x : E, ∃ n : ℕ, 0 < n ∧ ∃ r : O, ι r = (n : E) * x)
    (push : O →+* (ℚ ⊗[ℤ] R)) (back : R →+* E) :
    ∃ φ : E →ₐ[ℚ] (ℚ ⊗[ℤ] R), Function.Injective φ := by
  let ev : (ℚ ⊗[ℤ] R) →ₐ[ℚ] E := AlgHom.liftEquiv ℤ ℚ R E back.toIntAlgHom
  let : Nontrivial (ℚ ⊗[ℤ] R) := ev.toRingHom.domain_nontrivial
  obtain ⟨φ, _⟩ := extend_order_action ι hi den push
  exact ⟨φ.toRatAlgHom, φ.injective⟩

end Q473.Division
