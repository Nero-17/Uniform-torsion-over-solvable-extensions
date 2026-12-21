import Q473Plus.Effect.FixedCanonical
open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors
namespace Q473Plus.Effect.Payload

theorem volume_divisor_stalk_factor {X : Scheme.{0}} [IsIntegral X]
    {A : X.IdealSheafData} {B : X.Modules} (line : divisorLine A B)
    (toField : ∀ x : X, (X.presheaf.stalk x : Type) →+* X.functionField) :
    ∃ s : Γ(B,⊤), ∀ x : X,
      ∃ e : stalkSpace B x ≃ₗ[X.presheaf.stalk x] (X.presheaf.stalk x : Type),
        let a := e (B.presheaf.germ ⊤ x trivial s)
        idealStalk A x = Ideal.span {a} ∧ a ∈ (X.presheaf.stalk x : Type)⁰ ∧
        ∀ (frame h : X.functionField) (b : X.presheaf.stalk x),
          b ∈ idealStalk A x → h = toField x b * frame →
          ∃ q : X.functionField, (∃ c : X.presheaf.stalk x, q = toField x c * frame) ∧
            h = toField x a * q := by
  obtain ⟨_, s, hs⟩ := line
  refine ⟨s, fun x => ?_⟩
  obtain ⟨e, he⟩ := hs x
  refine ⟨e, he.1, he.2, ?_⟩
  intro frame h b hb eq
  rw [he.1, Ideal.mem_span_singleton] at hb
  obtain ⟨c, hc⟩ := hb
  exact ⟨toField x c * frame, ⟨c, rfl⟩, by rw [eq, hc, map_mul, mul_assoc]⟩

#print axioms volume_divisor_stalk_factor
end Q473Plus.Effect.Payload
