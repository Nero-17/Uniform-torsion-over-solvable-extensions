import Mathlib
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry
theorem section_nonempty {X : Scheme.{0}} (U : X.Opens) :
    Nontrivial Γ(X,U) ↔ Nonempty U := by
  constructor
  · intro h
    by_contra he
    have e : U = ⊥ := bot_unique fun x hx => (he ⟨⟨x,hx⟩⟩).elim
    subst U
    exact zero_ne_one (Subsingleton.elim (0 : Γ(X,⊥)) 1)
  · rintro ⟨⟨x,hx⟩⟩
    exact (X.presheaf.germ U x hx).hom.domain_nontrivial
end Q473Plus.Effect.Payload

