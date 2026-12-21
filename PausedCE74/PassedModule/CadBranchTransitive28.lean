import CadBranchConst25

namespace Q473Plus.Cad

theorem StalkAction.branch_const_transitive28
    {G Γ P F Ω : Type} [Group G] [Group Γ] [Group P]
    [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [CharZero F]
    (L : IntermediateField F Ω) [FiniteDimensional F L]
    (E : Type) [Field E] [Algebra F E] [Algebra L E]
    [IsScalarTower F L E] [FiniteDimensional L E]
    {m : ℕ} [MulAction G (Fin m)] [MulAction P (Fin m)]
    (A : StalkAction G Γ (Fin m)) (i : Fin m)
    [MulAction.IsPretransitive P (Fin m)]
    (degree : Module.finrank F L = m)
    (ρ : P →* Γ) (surj : Function.Surjective ρ)
    (lift : MulAction.stabilizer P i →* MulAction.stabilizer G i)
    (comm : ∀ h : MulAction.stabilizer P i, A.onBlock i (lift h) = ρ h) :
    (MulAction.stabilizer P i).index = Module.finrank F L ∧
    (A.onBlock i).range.index ∣ Module.finrank F L ∧
    (A.onBlock i).range.index * Module.finrank L E ∣ Module.finrank F E := by
  classical
  let label : (L →ₐ[F] Ω) ≃ Fin m :=
    Fintype.equivFinOfCardEq ((AlgHom.card F L Ω).trans degree)
  have full : MulAction.orbit P i = Set.univ := by
    ext j
    constructor
    · exact fun _ => Set.mem_univ _
    · intro _
      exact MulAction.exists_smul_eq P i j
  have branches : Nonempty ((L →ₐ[F] Ω) ≃ ↥(MulAction.orbit P i)) := by
    rw [full]
    exact ⟨label.trans (Equiv.Set.univ (Fin m)).symm⟩
  obtain ⟨e⟩ := branches
  exact A.branch_const_tower25 L E i e ρ surj lift comm

end Q473Plus.Cad
