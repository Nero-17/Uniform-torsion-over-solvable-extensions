import CadDegreeIndex09

namespace Q473Plus.Cad

theorem StalkAction.branch_const_tower25
    {G Γ P F Ω : Type} [Group G] [Group Γ] [Group P]
    [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [CharZero F]
    (L : IntermediateField F Ω) [FiniteDimensional F L]
    (E : Type) [Field E] [Algebra F E] [Algebra L E]
    [IsScalarTower F L E] [FiniteDimensional L E]
    {m : ℕ} [MulAction G (Fin m)] [MulAction P (Fin m)]
    (A : StalkAction G Γ (Fin m)) (i : Fin m)
    (branches : (L →ₐ[F] Ω) ≃ ↥(MulAction.orbit P i))
    (ρ : P →* Γ) (surj : Function.Surjective ρ)
    (lift : MulAction.stabilizer P i →* MulAction.stabilizer G i)
    (comm : ∀ h : MulAction.stabilizer P i, A.onBlock i (lift h) = ρ h) :
    (MulAction.stabilizer P i).index = Module.finrank F L ∧
    (A.onBlock i).range.index ∣ Module.finrank F L ∧
    (A.onBlock i).range.index * Module.finrank L E ∣ Module.finrank F E := by
  classical
  have deg : Nat.card ↥(MulAction.orbit P i) = Module.finrank F L := by
    rw [← Nat.card_congr branches, Nat.card_eq_fintype_card]
    exact AlgHom.card F L Ω
  have div := A.marked_orbit_dvd09 i ρ surj lift comm
  rw [deg] at div
  refine ⟨(Nat.card_congr (MulAction.orbitEquivQuotientStabilizer P i)).symm.trans deg,
    div, ?_⟩
  rw [← Module.finrank_mul_finrank F L E]
  obtain ⟨k,hk⟩ := div
  refine ⟨k, ?_⟩
  rw [hk, Nat.mul_right_comm]

end Q473Plus.Cad
