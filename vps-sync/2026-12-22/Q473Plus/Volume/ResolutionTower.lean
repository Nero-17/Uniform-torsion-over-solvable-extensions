import Q473Plus.Volume.ResolutionModel
open NormedSpace Set Filter LieAlgebra Topology
namespace Q473Plus.Volume
open Q473Plus.Cad
inductive ResolutionTower (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (T : ℕ → Subgroup G) (P : ℕ → ℝ → Prop) : Prop where
  | betti [CompactSpace G] [SecondCountableTopology G] [ZeroDimensionalSpace G]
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
    (models : ∀ᶠ b in atTop,
      (∀ n (g : T b), g.val ∈ retainedKernel ρ f (rationalCore p ρ H f hbr span) →
        ∀ q : T b ⧸ (T (b+n)).comap (T b).subtype, g • q = q) →
      ∃ v, ResolutionModel (p := p) T b ρ (rationalCore p ρ H f hbr span) f v P) :
      ResolutionTower p T P

theorem ResolutionTower.toGeometric {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {T : ℕ → Subgroup G} {P : ℕ → ℝ → Prop}
    (h : ResolutionTower p T P) : GeometricTower p T P := by
  cases h with
  | betti ρ he hr H eq u br range f hbr span dense models =>
    refine .betti ρ he hr H eq u br range f hbr span dense ?_
    filter_upwards [models] with b hb
    intro stable
    obtain ⟨v, data⟩ := hb stable
    exact ⟨v, ResolutionModel.stage T b ρ _ f v data⟩

end Q473Plus.Volume

