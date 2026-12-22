import Q473Plus.Lie.CokerDepth
namespace Q473Plus.Lie.Nearby
variable {R : Type} [CommRing R] {d r : ℕ}
noncomputable def blocksOf
    (T : (Fin r → Fin d → R) →ₗ[R] (Fin r → Fin d → R))
    (k l : Fin r) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i a => T (Pi.single l (Pi.single a 1)) k i

theorem blocks_act
    (T : (Fin r → Fin d → R) →ₗ[R] (Fin r → Fin d → R))
    (x : Fin r → Fin d → R) : act (blocksOf T) x = T x := by
  have eq : (∑ l, ∑ a, x l a • (Pi.single l (Pi.single a 1) : Fin r → Fin d → R)) = x := by
    funext k i
    simp [Finset.sum_apply,Pi.single_apply,ite_apply]
  conv_rhs => rw [← eq]
  funext k i
  simp only [act,blocksOf,Matrix.of_apply,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,mul_comm]
open Matrix
theorem sandwich_of_blocks {r d n p C : ℕ} [Fact p.Prime]
    (S : Set (Matrix (Fin d) (Fin d) ℤ_[p]))
    (U : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (quot : ∀ W : AddSubgroup (Fin r → Fin d → ℤ_[p]),
      (∀ x : Fin r → Fin d → ℤ_[p], (p : ℤ_[p])^n • x ∈ W) →
      (∀ g ∈ U, ∀ x ∈ W, (fun k => g.val *ᵥ x k) ∈ W) →
      ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℤ_[p] Y)
        (π : (Fin r → Fin d → ℤ_[p]) →ₗ[ℤ_[p]] Y) (t : Y →ₗ[ℤ_[p]] (Fin r → Fin d → ℤ_[p]))
        (α : (Fin r → Fin d → ℤ_[p]) →ₗ[ℤ_[p]] Y),
        (∀ x, x ∈ W ↔ ∃ y, π x = (p : ℤ_[p])^n • y) ∧
        (∀ x, t (π x) = (p : ℤ_[p])^n • x) ∧ (∀ y, π (t y) = (p : ℤ_[p])^n • y) ∧
        (∃ e : ℕ, Nat.card (Y ⧸ LinearMap.range α) = p^e ∧ p^e ≤ C) ∧
        (∀ k l, blocksOf (t.comp α) k l ∈ S)) :
    Sandwich S U (p : ℤ_[p]) n (Nat.log p C) r := by
  apply sandwich_of_degree
  intro W full stable
  obtain ⟨Y,add,modY,π,t,α,ker,left,right,degree,blocks⟩ := quot W full stable
  exact ⟨Y,add,modY,π,t,α,blocksOf (t.comp α),ker,left,right,degree,blocks,blocks_act _⟩
end Q473Plus.Lie.Nearby
