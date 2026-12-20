import MetricBettiGramTables

namespace Q473Plus.Effect.RankTables

/-- The inverse image of a lattice under the coordinate map scaled by
    the reciprocal of the index contains every multiple of the index. -/
theorem finite_scaled_overlattices (r j : ℕ) (hj : 0 < j) :
    Set.Finite {L : AddSubgroup (Fin r → ℤ) |
      ∀ x : Fin r → ℤ, (fun i => (j : ℤ) * x i) ∈ L} := by
  classical
  let rep : (Fin r → Fin j) → Fin r → ℤ := fun a i => (a i).val
  let code : AddSubgroup (Fin r → ℤ) → Set (Fin r → Fin j) :=
    fun L => {a | rep a ∈ L}
  have pos : 0 < (j : ℤ) := by exact_mod_cast hj
  have recover (x : Fin r → ℤ) :
      ∃ a : Fin r → Fin j, x = rep a + (fun i => (j : ℤ) * (x i / j)) := by
    refine ⟨fun i => ⟨(x i % (j : ℤ)).toNat, ?_⟩, ?_⟩
    · have := Int.emod_lt_of_pos (x i) pos
      omega
    · funext i
      change x i = (((x i % (j : ℤ)).toNat : ℕ) : ℤ) + (j : ℤ) * (x i / j)
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')]
      exact (Int.emod_add_mul_ediv (x i) j).symm
  refine Set.Finite.of_finite_image (f := code) (Set.toFinite _) ?_
  intro L hL M hM he
  change ∀ x : Fin r → ℤ, (fun i => (j : ℤ) * x i) ∈ L at hL
  change ∀ x : Fin r → ℤ, (fun i => (j : ℤ) * x i) ∈ M at hM
  ext x
  obtain ⟨a, ha⟩ := recover x
  have eq : rep a ∈ L ↔ rep a ∈ M := by
    change a ∈ code L ↔ a ∈ code M
    rw [he]
  rw [ha, L.add_mem_cancel_right (hL (fun i => x i / j)),
    M.add_mem_cancel_right (hM (fun i => x i / j))]
  exact eq

end Q473Plus.Effect.RankTables
