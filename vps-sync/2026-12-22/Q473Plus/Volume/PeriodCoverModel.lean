import Q473Plus.Volume.ResolutionTower
import Q473Plus.PeriodDescent

open NormedSpace Set Filter LieAlgebra Topology Module
namespace Q473Plus.Volume
open Q473Plus.Cad
inductive PeriodCoverModel {p : ℕ} [Fact p.Prime] {G A L : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]
    [LieRing L] [LieAlgebra ℚ L]
    (T : ℕ → Subgroup G) (b : ℕ) (ρ : G →* Aˣ) (D : LieIdeal ℚ L)
    (f : L →ₗ[ℚ] A) (P : ℕ → ℝ → Prop) : Prop where
  | fibre {U V : Type} [Group U] [Group V]
    {B k W : Type} [Group B] [TopologicalSpace B] [T1Space B]
    [NontriviallyNormedField k] [NormedAddCommGroup W] [NormedSpace k W]
    (π : U →* V) (sur : Function.Surjective π)
    (γ : U →* T b) (dense : DenseRange γ)
    (μ : U →* B) (M : Subgroup B) (hm : IsPreconnected (M : Set B))
    (hf : (π.ker.map μ : Set B).Finite)
    (hc : ∀ a ∈ π.ker.map μ, ContinuousOn (fun g : B => g * a * g⁻¹) (M : Set B))
    (hn : ∀ a ∈ π.ker.map μ, ∀ g ∈ M, g * a * g⁻¹ ∈ π.ker.map μ)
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
      ∃ v, ResolutionModel (p := p) T b ρ D f v P) :
    PeriodCoverModel (p := p) T b ρ D f P

theorem ResolutionTower.ofPeriod (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (T : ℕ → Subgroup G) (P : ℕ → ℝ → Prop)
    [CompactSpace G] [SecondCountableTopology G] [ZeroDimensionalSpace G]
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] [SecondCountableTopology ℚ_[p]]
    {A L V : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [LieRing L] [LieAlgebra ℚ L] [IsSemisimple ℚ L]
  [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]
  [LieRing V] [LieAlgebra ℚ_[p] V] [IsSemisimple ℚ_[p] V] [Module.Finite ℚ_[p] V]

(ρ : G →* Aˣ) (he : Topology.IsEmbedding (fun g => (ρ g : A)))
    (hr : 0 < (expSeries ℚ_[p] A).radius)
    (H : Subgroup G) 
    (eq : (⋂ j, (T j : Set G)) = (H : Set G))
    (u : V →ₗ[ℚ_[p]] A) (br : ∀ x y, u ⁅x,y⁆ = u x * u y - u y * u x)
    (range : LinearMap.range u = curveSpace ℚ_[p] ρ ⊤)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (span : Submodule.span ℚ_[p] (Set.range f) = curveSpace ℚ_[p] ρ ⊤)
    (dense : Dense {g : G | ∃ a : L ≃ₗ⁅ℚ⁆ L, ∀ x, f (a x) = adjointMatrix ρ g (f x)})
    (op : ∀ j, IsOpen (T j : Set G))
    (models : ∀ᶠ b in atTop, PeriodCoverModel (p := p) T b ρ
      (rationalCore p ρ H f hbr span) f P) : ResolutionTower p T P := by
  refine .betti ρ he hr H eq u br range f hbr span dense ?_
  filter_upwards [models] with b hb
  intro stable
  cases hb with
  | fibre π sur γ denseγ μ M hm hf hc hn act mul one bracket hl centre curves embed inj
      α betti padic build =>
    choose σ equiv trans using descend_stage_of_fibre T b op ρ f
      (rationalCore p ρ H f hbr span) stable π sur γ denseγ μ M hm hf hc hn act mul
      one bracket hl centre curves embed inj α betti padic
    exact build σ equiv trans

end Q473Plus.Volume

