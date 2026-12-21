import Q473VolumeDivisorStalkFactor
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.Payload

theorem volume_divisor_restriction_zero {X : Scheme.{0}} [IsIntegral X]
    {A : X.IdealSheafData} {B : X.Modules} (line : divisorLine A B)
    (toField : ∀ x : X, (X.presheaf.stalk x : Type) →+* X.functionField)
    {V W : Type} [AddCommGroup V] [AddCommGroup W]
    (res : V →+ W)
    (atPoint : ∀ x : X, W →+ ((X.presheaf.stalk x : Type) ⧸ idealStalk A x))
    (coeff : ∀ x : X, V → X.presheaf.stalk x)
    (compat : ∀ x v, atPoint x (res v) = Ideal.Quotient.mk (idealStalk A x) (coeff x v))
    (frame : X → X.functionField) (value : V → X.functionField)
    (eval : ∀ x v, value v = toField x (coeff x v) * frame x) :
    ∃ s : Γ(B,⊤), ∀ x : X,
      ∃ e : stalkSpace B x ≃ₗ[X.presheaf.stalk x] (X.presheaf.stalk x : Type),
        let a := e (B.presheaf.germ ⊤ x trivial s)
        idealStalk A x = Ideal.span {a} ∧
        ∀ v, res v = 0 → coeff x v ∈ idealStalk A x ∧
          ∃ c : X.presheaf.stalk x, value v = toField x a * (toField x c * frame x) := by
  obtain ⟨s, hs⟩ := volume_divisor_stalk_factor line toField
  refine ⟨s, fun x => ?_⟩
  obtain ⟨e, he⟩ := hs x
  refine ⟨e, he.1, ?_⟩
  intro v hv
  have mem : coeff x v ∈ idealStalk A x := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← compat x v, hv, map_zero]
  obtain ⟨q, ⟨c, hc⟩, eq⟩ := he.2.2 (frame x) (value v) (coeff x v) mem (eval x v)
  exact ⟨mem, c, by rw [← hc]; exact eq⟩

#print axioms volume_divisor_restriction_zero
end Q473Plus.Effect.Payload
