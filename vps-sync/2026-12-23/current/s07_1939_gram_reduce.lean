import Mathlib

open Matrix

theorem gram_reduce_1939 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (D ℓ : ℕ) (L : Type*) [Field L] [CharP L ℓ]
    (hpos : 0 < G.det.natAbs) (hbound : G.det.natAbs ≤ D) (hlt : D < ℓ) :
    let M := (Int.castRingHom L).mapMatrix G
    let B := M.det⁻¹ • (Int.castRingHom L).mapMatrix G.adjugate
    M.det ≠ 0 ∧ M * B = 1 ∧ B * M = 1 ∧
      (∀ i j, (∑ k, M i k * B k j) = if i = j then 1 else 0) ∧
      (∀ i j, (∑ k, B i k * M k j) = if i = j then 1 else 0) := by
  intro M B
  have hn : M.det ≠ 0 := by
    dsimp only [M]
    rw [← RingHom.map_det]
    change (G.det : L) ≠ 0
    intro hz
    have hd := (CharP.intCast_eq_zero_iff L ℓ G.det).mp hz
    rw [Int.natCast_dvd] at hd
    exact (not_le_of_gt (lt_of_le_of_lt hbound hlt)) (Nat.le_of_dvd hpos hd)
  have hb : B = M.det⁻¹ • M.adjugate := by
    dsimp only [B, M]
    rw [RingHom.map_adjugate]
  have h₁ : M * B = 1 := by
    rw [hb, mul_smul_comm, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have h₂ : B * M = 1 := by
    rw [hb, smul_mul_assoc, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hn, one_smul]
  refine ⟨hn, h₁, h₂, ?_, ?_⟩
  · intro i j
    rw [← Matrix.mul_apply, h₁, Matrix.one_apply]
  · intro i j
    rw [← Matrix.mul_apply, h₂, Matrix.one_apply]
