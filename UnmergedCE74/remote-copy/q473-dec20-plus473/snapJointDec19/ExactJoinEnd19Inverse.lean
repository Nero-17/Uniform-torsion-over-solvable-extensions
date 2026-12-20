import Q473Plus.Lie.QuotientSandwich

namespace Q473Plus.Lie.Nearby
open Matrix
variable {R : Type} [CommRing R] {r d n b : ℕ}

theorem inverse_sandwich_end19 (S : Set (Matrix (Fin d) (Fin d) R))
    (U : Subgroup (Matrix (Fin d) (Fin d) R)ˣ) (q : R)
    (inj : Function.Injective fun x : Fin r → Fin d → R => q^n • x)
    (quot : ∀ W : AddSubgroup (Fin r → Fin d → R),
      (∀ x : Fin r → Fin d → R, q^n • x ∈ W) →
      (∀ g ∈ U, ∀ x ∈ W, (fun k => g.val *ᵥ x k) ∈ W) →
      ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module R Y)
        (π : (Fin r → Fin d → R) →ₗ[R] Y) (t : Y →ₗ[R] (Fin r → Fin d → R))
        (α : (Fin r → Fin d → R) →ₗ[R] Y) (β : Y →ₗ[R] (Fin r → Fin d → R))
        (a : ℕ) (u : Rˣ) (f : Fin r → Fin r → Matrix (Fin d) (Fin d) R),
        (∀ x, x ∈ W ↔ ∃ y, π x = q^n • y) ∧
        (∀ x, t (π x) = q^n • x) ∧ (∀ y, π (t y) = q^n • y) ∧
        a ≤ b ∧ (∀ y, α (β y) = (q^a * (u : R)) • y) ∧
        (∀ k l, f k l ∈ S) ∧ (∀ x, act f x = t (α x))) :
    Sandwich S U q n b r := by
  apply sandwich_of_quotient S U q inj
  intro W full stable
  obtain ⟨Y,add,modY,π,t,α,β,a,u,f,ker,left,right,le,inv,blocks,comp⟩ := quot W full stable
  refine ⟨Y,add,modY,π,t,α,f,ker,left,right,?_,blocks,comp⟩
  intro y
  refine ⟨(q^(b-a) * (↑(u⁻¹) : R)) • β y, ?_⟩
  rw [map_smul,inv,← mul_smul]
  congr 1
  rw [mul_mul_mul_comm, Units.inv_mul, mul_one, ← pow_add, Nat.sub_add_cancel le]

#print axioms inverse_sandwich_end19
end Q473Plus.Lie.Nearby
