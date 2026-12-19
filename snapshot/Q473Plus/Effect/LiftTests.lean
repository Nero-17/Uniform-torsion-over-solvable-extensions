import Q473Plus.Effect.LiftUnit
import Q473Plus.Effect.PairingQuery
namespace Q473Plus.Effect.Atlas.Query
open Matrix
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r m n p : ℕ}

def liftTests (one : R) (e : Fin m × Fin r × Fin r ≃ Fin n) (mark : Fin m → Fin r → Fin p)
    (variety : Query R (Fin p ⊕ Fin 1 × Fin r)) (graph : Query R (Fin p ⊕ Fin 3 × Fin r)) :
    Query R (Fin n ⊕ Fin p) :=
  eachQuery one fun i => .both (liftUnit one (fun l t => Sum.inl (e (i,l,t))))
    (translationTest one (fun l t => Sum.inl (e (i,l,t))) Sum.inr (Sum.inr ∘ mark i) variety graph)

theorem liftTests_spec (c : R → k) (one : R) (hone : c one = 1)
    (e : Fin m × Fin r × Fin r ≃ Fin n) (mark : Fin m → Fin r → Fin p)
    (variety : Query R (Fin p ⊕ Fin 1 × Fin r)) (graph : Query R (Fin p ⊕ Fin 3 × Fin r))
    (x : Fin p → Ω) (u : Fin n → Ω) :
    holds c (liftTests one e mark variety graph) (Sum.elim u x) ↔
      ∃ A : Fin m → (Matrix (Fin r) (Fin r) Ω)ˣ,
        (∀ i l t, u (e (i,l,t)) = (A i).val l t) ∧
        ∀ i (y : Fin r → Ω), y ≠ 0 ∧ holds c variety (Sum.elim x (fun j => y j.2)) →
          holds c graph (Sum.elim x (triple y (x ∘ mark i) ((A i).val *ᵥ y))) := by
  simp only [liftTests,eachQuery_spec,holds,liftUnit_spec c one hone,translationTest_spec,
    Function.comp_def,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro h
    exact ⟨fun i => (h i).1.unit, fun _ _ _ => rfl,fun i => (h i).2⟩
  · rintro ⟨A,entries,g⟩ i
    have eq : (Matrix.of fun l t => u (e (i,l,t))) = (A i).val := Matrix.ext (entries i)
    rw [eq]
    exact ⟨(A i).isUnit,g i⟩
end Q473Plus.Effect.Atlas.Query
