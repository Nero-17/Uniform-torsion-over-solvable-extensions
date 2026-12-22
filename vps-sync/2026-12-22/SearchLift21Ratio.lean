import SearchLift21Raw
namespace Q473Plus.Effect.FiniteProof.Lift19

theorem ratio21 {Ω : Type} [Field Ω] (A B : Ω) (h : B ≠ 0)
    (G : (Fin 1 → Ω) → Prop) (eq : ∀ y, G y ↔ y 0 * B = A) : ∃! y, G y := by
  refine ⟨fun _ => A / B, (eq _).mpr (div_mul_cancel₀ A h), ?_⟩
  intro y hy
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact (eq_div_iff h).mpr ((eq y).mp hy)

theorem ratioOn21 {Ω X : Type} [Field Ω] (D : X → Prop) (A B : X → Ω)
    (G : X → (Fin 1 → Ω) → Prop) (hb : ∀ x, D x → B x ≠ 0)
    (eq : ∀ x y, G x y ↔ D x ∧ y 0 * B x = A x) : ∀ x, D x → ∃! y, G x y := by
  intro x hx
  exact ratio21 (A x) (B x) (hb x hx) (G x) (fun y => (eq x y).trans (and_iff_right hx))

#print axioms ratio21
#print axioms ratioOn21
end Q473Plus.Effect.FiniteProof.Lift19
