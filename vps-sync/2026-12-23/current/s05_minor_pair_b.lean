import Mathlib

namespace Q473.MinorB
open Matrix
open scoped Matrix

/-- The rank witness is an r-row projection of r selected image columns
whose determinant is a unit modulo p². -/
theorem image_size {p m n r : ℕ} [Fact p.Prime]
    (L : (Fin n → ZMod (p^2)) →ₗ[ZMod (p^2)] (Fin m → ZMod (p^2)))
    (v : Fin r → Fin n → ZMod (p^2)) (rows : Fin r → Fin m)
    (hu : IsUnit (Matrix.of (fun i j => L (v j) (rows i))).det) :
    p^(2*r) ≤ Nat.card (LinearMap.range L) ∧
    ∃ k : ℕ, Nat.card (LinearMap.range L) = p^k := by
  classical
  let M : Matrix (Fin r) (Fin r) (ZMod (p^2)) :=
    Matrix.of (fun i j => L (v j) (rows i))
  let f : (Fin r → ZMod (p^2)) → LinearMap.range L :=
    fun x => ⟨L (∑ j, x j • v j), _, rfl⟩
  have coord (x : Fin r → ZMod (p^2)) :
      (fun i => (f x).val (rows i)) = M *ᵥ x := by
    ext i
    simp [f, M, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have inj : Function.Injective f := by
    intro x y h
    have eq : M *ᵥ x = M *ᵥ y := by rw [← coord, ← coord, h]
    have e := congrArg (fun z => M⁻¹ *ᵥ z) eq
    change M⁻¹ *ᵥ (M *ᵥ x) = M⁻¹ *ᵥ (M *ᵥ y) at e
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.nonsing_inv_mul M hu,
      one_mulVec, one_mulVec] at e
    exact e
  have card (a : ℕ) : Nat.card (Fin a → ZMod (p^2)) = p^(2*a) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
  constructor
  · rw [← card]
    exact Nat.card_le_card_of_injective f inj
  · have dvd : Nat.card (LinearMap.range L) ∣ Nat.card (Fin m → ZMod (p^2)) :=
      (LinearMap.range L).toAddSubgroup.card_addSubgroup_dvd_card
    rw [card] at dvd
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp dvd
    exact ⟨k, hk⟩
end Q473.MinorB
