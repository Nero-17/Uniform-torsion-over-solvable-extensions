import Q473Plus.Lie.PairDepth
import Q473Plus.Lie.QuotientSandwich
namespace Q473Plus.Lie.Nearby
theorem coker_depth {p C : ℕ} [Fact p.Prime] {X Y : Type}
    [AddCommGroup X] [AddCommGroup Y] [Module ℤ_[p] X] [Module ℤ_[p] Y]
    (α : X →ₗ[ℤ_[p]] Y)
    (degree : ∃ e : ℕ, Nat.card (Y ⧸ LinearMap.range α) = p^e ∧ p^e ≤ C)
    (y : Y) : ∃ x, α x = (p : ℤ_[p])^(Nat.log p C) • y := by
  obtain ⟨e,eq,le⟩ := degree
  have he := Nat.le_log_of_pow_le (Fact.out : p.Prime).one_lt le
  have hy : Nat.card (Y ⧸ LinearMap.range α) • (LinearMap.range α).mkQ y = 0 :=
    card_nsmul_eq_zero'
  rw [eq,← map_nsmul] at hy
  have mem : p^e • y ∈ LinearMap.range α := (Submodule.Quotient.mk_eq_zero _).mp hy
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow] at mem
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le he
  rw [hm,add_comm,pow_add,mul_smul]
  exact (LinearMap.range α).smul_mem _ mem

open Matrix
theorem sandwich_of_degree {r d n p C : ℕ} [Fact p.Prime]
    (S : Set (Matrix (Fin d) (Fin d) ℤ_[p]))
    (U : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (quot : ∀ W : AddSubgroup (Fin r → Fin d → ℤ_[p]),
      (∀ x : Fin r → Fin d → ℤ_[p], (p : ℤ_[p])^n • x ∈ W) →
      (∀ g ∈ U, ∀ x ∈ W, (fun k => g.val *ᵥ x k) ∈ W) →
      ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℤ_[p] Y)
        (π : (Fin r → Fin d → ℤ_[p]) →ₗ[ℤ_[p]] Y) (t : Y →ₗ[ℤ_[p]] (Fin r → Fin d → ℤ_[p]))
        (α : (Fin r → Fin d → ℤ_[p]) →ₗ[ℤ_[p]] Y)
        (f : Fin r → Fin r → Matrix (Fin d) (Fin d) ℤ_[p]),
        (∀ x, x ∈ W ↔ ∃ y, π x = (p : ℤ_[p])^n • y) ∧
        (∀ x, t (π x) = (p : ℤ_[p])^n • x) ∧ (∀ y, π (t y) = (p : ℤ_[p])^n • y) ∧
        (∃ e : ℕ, Nat.card (Y ⧸ LinearMap.range α) = p^e ∧ p^e ≤ C) ∧
        (∀ k l, f k l ∈ S) ∧ (∀ x, act f x = t (α x))) :
    Sandwich S U (p : ℤ_[p]) n (Nat.log p C) r := by
  apply sandwich_of_quotient S U (p : ℤ_[p])
  · exact smul_right_injective _ (pow_ne_zero _ (NeZero.ne _))
  intro W full stable
  obtain ⟨Y,add,modY,π,t,α,f,ker,left,right,degree,blocks,comp⟩ := quot W full stable
  exact ⟨Y,add,modY,π,t,α,f,ker,left,right,coker_depth α degree,blocks,comp⟩
end Q473Plus.Lie.Nearby
