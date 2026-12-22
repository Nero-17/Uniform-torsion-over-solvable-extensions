import Q473Plus.Effect.RootMarking
import Q473Plus.Effect.FieldSolver
import Q473Plus.Effect.RawBetti
namespace Q473Plus.Effect.RankTables
open Q473Plus.Effect.Atlas

theorem canonical_level_root (m : ℕ) :
    ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ (level m) := by
  obtain ⟨χ,hχ⟩ := root_marking ℚ (level m) (by unfold level; positivity)
  exact ⟨_,hχ⟩

noncomputable def levelRoot (m : ℕ) := (canonical_level_root m).choose
noncomputable def levelCoefficient (m j : ℕ) := levelRoot m ^ j

theorem level_coefficient_specialize (m : ℕ) (K : Type) [Field K] [NumberField K]
    (solver : Query ℕ Empty → Bool)
    (correct : ∀ (Ω : Type) [Field Ω] [Algebra (AlgebraicClosure ℚ) Ω] [IsAlgClosed Ω],
      ∀ q, solver q = true ↔ Query.holds (levelCoefficient m) q (Empty.elim : Empty → Ω)) :
    ∃ (ι : AlgebraicClosure ℚ →+* AlgebraicClosure K) (ζ : AlgebraicClosure K),
      IsPrimitiveRoot ζ (level m) ∧
      (ι ∘ levelCoefficient m) 0 = 1 ∧
      (∀ j, (ι ∘ levelCoefficient m) j = ζ ^ j) ∧
      (∀ j, (ι ∘ levelCoefficient m) j ∈ IntermediateField.adjoin ℚ
        {z : AlgebraicClosure K | z^(level m) = 1}) ∧
      ∀ (Ω : Type) [Field Ω] [Algebra (AlgebraicClosure K) Ω] [IsAlgClosed Ω],
        ∀ q, solver q = true ↔ Query.holds (ι ∘ levelCoefficient m) q (Empty.elim : Empty → Ω) := by
  let ι : AlgebraicClosure ℚ →+* AlgebraicClosure K :=
    (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K).toRingHom
  have h : IsPrimitiveRoot (ι (levelRoot m)) (level m) :=
    ((canonical_level_root m).choose_spec).map_of_injective ι.injective
  refine ⟨ι,ι (levelRoot m),h,by simp [levelCoefficient],fun j => map_pow ι _ j,?_,
    fun Ω _ _ _ q => Query.solver_after_embedding _ ι solver correct Ω q⟩
  intro j
  change ι (levelRoot m ^ j) ∈ _
  rw [map_pow]
  exact pow_mem (IntermediateField.subset_adjoin ℚ {z : AlgebraicClosure K | z^(level m) = 1} (show ι (levelRoot m) ∈ {z : AlgebraicClosure K | z^(level m) = 1} from h.pow_eq_one)) j
end Q473Plus.Effect.RankTables
