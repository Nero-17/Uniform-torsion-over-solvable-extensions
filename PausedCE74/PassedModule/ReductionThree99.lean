import MatrixThree98
namespace Q473Plus.Lie.Grid.Model
variable {d : ℕ} {G : Type*} [Group G]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[3]
theorem reduction_three99 (A : M)
    (h : (PadicInt.toZModPow (p := 3) 1).mapMatrix A = 1) :
    ∃ B : M, A = 1 + 3 * B := by
  have hz : (PadicInt.toZModPow (p := 3) 1).mapMatrix (A - 1) = 0 := by
    rw [map_sub, h, map_one, sub_self]
  have hd (i j : Fin d) : (3 : ℤ_[3]) ∣ (A - 1) i j := by
    have he : PadicInt.toZModPow (p := 3) 1 ((A - 1) i j) = 0 :=
      congrArg (fun B => B i j) hz
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at he
    simpa using he
  choose B hB using hd
  refine ⟨Matrix.of B, ?_⟩
  have e : A - 1 = (3:ℤ_[3]) • (Matrix.of B : M) := by
    apply Matrix.ext
    intro i j
    exact hB i j
  have hs : (3:ℤ_[3]) • (Matrix.of B : M) = (3:M) * Matrix.of B := by
    simpa using (Nat.cast_smul_eq_nsmul ℤ_[3] 3 (Matrix.of B : M)).trans (nsmul_eq_mul 3 (Matrix.of B : M))
  rw [hs] at e
  exact (sub_eq_iff_eq_add'.mp e)
theorem finite_reduction_three99 (τ : G →* Mˣ) (g : G) (hg : IsOfFinOrder g)
    (h : (PadicInt.toZModPow (p := 3) 1).mapMatrix (τ g).val = 1) : τ g = 1 :=
  finite_matrix_three98 τ g hg (reduction_three99 _ h)
end Q473Plus.Lie.Grid.Model
