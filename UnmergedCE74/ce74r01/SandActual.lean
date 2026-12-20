import Coker

namespace Q473Plus.Lie.Nearby
open Matrix
variable {R : Type} [CommRing R] {r d n b : ℕ}

theorem coker_sandwich_actual (S : Set (Matrix (Fin d) (Fin d) R))
    (U : Subgroup (Matrix (Fin d) (Fin d) R)ˣ) (ℓ : ℕ)
    (inj : Function.Injective fun x : Fin r → Fin d → R => (ℓ : R)^n • x)
    (quot : ∀ W : AddSubgroup (Fin r → Fin d → R),
      (∀ x : Fin r → Fin d → R, (ℓ : R)^n • x ∈ W) →
      (∀ g ∈ U, ∀ x ∈ W, (fun k => g.val *ᵥ x k) ∈ W) →
      ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module R Y)
        (π : (Fin r → Fin d → R) →ₗ[R] Y) (t : Y →ₗ[R] (Fin r → Fin d → R))
        (α : (Fin r → Fin d → R) →ₗ[R] Y)
        (a : ℕ) (f : Fin r → Fin r → Matrix (Fin d) (Fin d) R),
        (∀ x, x ∈ W ↔ ∃ y, π x = (ℓ : R)^n • y) ∧
        (∀ x, t (π x) = (ℓ : R)^n • x) ∧ (∀ y, π (t y) = (ℓ : R)^n • y) ∧
        a ≤ b ∧ Nat.card (Y ⧸ α.range) = ℓ ^ a ∧
        (∀ k l, f k l ∈ S) ∧ (∀ x, act f x = t (α x))) :
    Sandwich S U (ℓ : R) n b r := by
  apply sandwich_of_quotient S U (ℓ : R) inj
  intro W full stable
  obtain ⟨Y,add,modY,π,t,α,a,f,ker,left,right,le,order,blocks,comp⟩ := quot W full stable
  refine ⟨Y,add,modY,π,t,α,f,ker,left,right,?_,blocks,comp⟩
  exact coker_degree_lift α ℓ a b order le

#print axioms coker_sandwich_actual
end Q473Plus.Lie.Nearby

