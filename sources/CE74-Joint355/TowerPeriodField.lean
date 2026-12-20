import TowerCoordinateField
import TowerPeriodSource

namespace Q473Plus.Cad
open scoped Classical

theorem period_field_targets {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
    (σ : G →* (Ω ≃ₐ[ℂ] Ω)) (H : Subgroup G) (N : ℕ → Subgroup G)
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)]
    (pull : ∀ n, (G ⧸ (H ⊔ N n)) → (K n →ₐ[ℂ] Ω))
    (equiv : ∀ n (g : G) s z, σ g (pull n s z) = pull n (g • s) z)
    {I : ℕ → Type} [∀ n, Fintype (I n)] (y : ∀ n, I n → K n)
    (generate : ∀ n, IntermediateField.adjoin ℂ (Set.range (y n)) = ⊤)
    (positive : ∀ n, ∃ x : K n, Transcendental ℂ x) :
    ∀ n, (pull n (↑(1 : G))).fieldRange.FG ∧
      (pull n (↑(1 : G))).fieldRange ≠ ⊥ ∧
      (∀ g ∈ H ⊔ N n, ∀ z ∈ (pull n (↑(1 : G))).fieldRange, σ g z = z) := by
  obtain ⟨vary, fixed⟩ := period_coordinate_inputs σ H N pull equiv y
    (fun n => tower_generators_vary (y n) (generate n) (positive n))
  intro n
  let x := fun i => pull n (↑(1 : G)) (y n i)
  have eq : (pull n (↑(1 : G))).fieldRange = IntermediateField.adjoin ℂ (Set.range x) := by
    ext z
    exact (tower_coordinate_field (pull n (↑(1 : G))) (y n) (generate n) z).symm
  rw [eq]
  refine ⟨⟨Finset.univ.image x, by simp⟩, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := vary n
    intro h
    apply hi
    rw [← h]
    exact IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  · exact fun g hg => coordinates_fixed x (σ g) (fixed n g hg)

end Q473Plus.Cad
