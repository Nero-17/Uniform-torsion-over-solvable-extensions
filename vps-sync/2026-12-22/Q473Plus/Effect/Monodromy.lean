import Q473Plus.Volume.NormalTowerGrowth
import Q473Plus.PeriodDescent

open NormedSpace Set Filter LieAlgebra Topology Module
namespace Q473Plus.Volume
open Q473Plus.Cad
theorem periodCover_of_dense_monodromy {p : ℕ} [Fact p.Prime] {G A L : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]
    [LieRing L] [LieAlgebra ℚ L]
    (T : ℕ → Subgroup G) (b : ℕ) (ρ : G →* Aˣ) (D : LieIdeal ℚ L)
    (f : L →ₗ[ℚ] A) (P : ℕ → ℝ → Prop)
 {U V : Type} [Group U] [Group V]
    {B k W : Type} [Group B] [TopologicalSpace B] [T1Space B]
    [NontriviallyNormedField k] [NormedAddCommGroup W] [NormedSpace k W]
    (π : U →* V) (sur : Function.Surjective π)
    (γ : U →* T b) (dense : DenseRange γ)
    (μ : U →* B) (M : Subgroup B) (hm : IsPreconnected (M : Set B))
    (hf : (π.ker.map μ : Set B).Finite)
    (hc : ∀ a ∈ π.ker.map μ, ContinuousOn (fun g : B => g * a * g⁻¹) (M : Set B))
    (inside : ∀ g, μ g ∈ M)
    (denseM : (M : Set B) ⊆ closure (Set.range μ))
    (act : B → W →L[k] W) (mul : ∀ a b x, act (a * b) x = act a (act b x))
    (one : ∀ x, act 1 x = x)
    (bracket : W →ₗ[k] W →ₗ[k] W)
    (hl : ∀ a ∈ π.ker.map μ, ∀ x y, act a (bracket x y) = bracket (act a x) (act a y))
    (centre : ∀ x : W, (∀ y : W, bracket x y = 0) → x = 0)
    (curves : ∀ x : W, ∃ c : k → B, (∀ᶠ t in 𝓝 0, c t ∈ M) ∧
      ∀ y : W, HasDerivAt (fun t => act (c t) y) (bracket x y) (0 : k))
    (embed : retainedSum D → W) (inj : Function.Injective embed)
    (α : U → retainedSum D → retainedSum D)
    (betti : ∀ a x, embed (α a x) = act (μ a) (embed x))
    (padic : ∀ a x, f (α a x).val = adjointMatrix ρ (γ a).val (f x.val))
    (build : ∀ σ : ∀ n, V →* Equiv.Perm (T b ⧸ (T (b+n)).comap (T b).subtype),
      (∀ n a x, σ n (π a) x = γ a • x) →
      (∀ n x y, ∃ v, σ n v x = y) →
      ∃ v, ResolutionModel (p := p) T b ρ D f v P): PeriodCoverModel (p := p) T b ρ D f P := by
  refine .fibre π sur γ dense μ M hm hf hc ?_ act mul one bracket hl centre curves embed inj α betti padic build
  intro a ha g hg
  have sub : Set.range μ ⊆ (M : Set B) := Set.range_subset_iff.mpr inside
  have h := (hc a ha g hg).mono sub
  have imageSub : (fun z : B => z * a * z⁻¹) '' Set.range μ ⊆ (π.ker.map μ : Set B) := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨y, hy, rfl⟩ := ha
    refine ⟨x * y * x⁻¹, ?_, by simp⟩
    change π y = 1 at hy
    change π (x * y * x⁻¹) = 1
    simp [hy]
  exact (closure_minimal imageSub hf.isClosed) (h.mem_closure_image (denseM hg))
end Q473Plus.Volume
#print axioms Q473Plus.Volume.periodCover_of_dense_monodromy
