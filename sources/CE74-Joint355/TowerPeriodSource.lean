import TowerPeriod
import TowerPullbackFixed

open Q473Plus.Volume
namespace Q473Plus.Cad

/-- The fibre image lies in one normal subgroup common to all levels. -/
theorem period_descent_of_fibre_image {U V G : Type} [Group U] [Group V] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (π : U →* V) (sur : Function.Surjective π)
    (γ : U →* G) (dense : DenseRange γ)
    (T : ℕ → Subgroup G) [∀ j, Fintype (G ⧸ T j)]
    (op : ∀ j, IsOpen (T j : Set G))
    (D : Subgroup G) [dnormal : D.Normal]
    (fibre : ∀ a, π a = 1 → γ a ∈ D) (inside : ∀ j, D ≤ T j) :
    ∃ σ : ∀ j, V →* Equiv.Perm (G ⧸ T j),
      (∀ j a x, σ j (π a) x = γ a • x) ∧
      (∀ j x y, ∃ v, σ j v x = y) ∧
      ∀ j a n, fixedSheets (σ j (π a)) n =
        fixedSheets (MulAction.toPermHom G (G ⧸ T j) (γ a)) n := by
  apply period_sheet_descent π sur γ dense T op
  intro j a ha x
  refine QuotientGroup.induction_on x ?_
  intro b
  change (↑(γ a * b) : G ⧸ T j) = ↑b
  symm
  apply QuotientGroup.eq.mpr
  apply inside j
  simpa only [inv_inv, mul_assoc] using dnormal.conj_mem (γ a) (fibre a ha) b⁻¹

/-- Equivariant pullbacks indexed by sheets specialize at the identity sheet. -/
theorem period_coordinate_inputs {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
    (σ : G →* (Ω ≃ₐ[ℂ] Ω)) (H : Subgroup G) (N : ℕ → Subgroup G)
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)]
    (pull : ∀ n, (G ⧸ (H ⊔ N n)) → (K n →ₐ[ℂ] Ω))
    (equiv : ∀ n (g : G) s z, σ g (pull n s z) = pull n (g • s) z)
    {I : ℕ → Type} (y : ∀ n, I n → K n)
    (nonconstant : ∀ n, ∃ i, y n i ∉ (⊥ : IntermediateField ℂ (K n))) :
    (∀ n, ∃ i, pull n (↑(1 : G)) (y n i) ∉ (⊥ : IntermediateField ℂ Ω)) ∧
    (∀ n, ∀ g ∈ H ⊔ N n, ∀ i,
      σ g (pull n (↑(1 : G)) (y n i)) = pull n (↑(1 : G)) (y n i)) := by
  have fixed (n : ℕ) (g : G) (hg : g ∈ H ⊔ N n) (z : K n) :
      σ g (pull n (↑(1 : G)) z) = pull n (↑(1 : G)) z := by
    have hs : g • (↑(1 : G) : G ⧸ (H ⊔ N n)) = ↑(1 : G) := by
      change (↑(g * 1) : G ⧸ (H ⊔ N n)) = ↑(1 : G)
      symm
      apply QuotientGroup.eq.mpr
      simpa using hg
    rw [equiv, hs]
  exact pullback_coordinate_inputs σ H N (fun n => pull n (↑(1 : G)))
    (fun n g hg => fixed n g ((show H ≤ H ⊔ N n from le_sup_left) hg))
    (fun n g hg => fixed n g ((show N n ≤ H ⊔ N n from le_sup_right) hg))
    y nonconstant

end Q473Plus.Cad
