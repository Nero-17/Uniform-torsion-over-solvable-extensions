import Q473Plus.Volume.PeriodCoverModel
import Q473Plus.Cad.Tower
import Q473Plus.Cad.ReductionTopology
open NormedSpace Set Filter LieAlgebra Topology Module
namespace Q473Plus.Volume
open Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]
  {Γ : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])} {G : Subgroup Γ}

noncomputable abbrev periodReduction (G : Subgroup Γ) (j : ℕ) := (reduceAt Γ j).comp G.subtype

noncomputable abbrev periodLevel (H : Subgroup G) (j : ℕ) :=
  (H.map (periodReduction G j)).comap (periodReduction G j)

theorem period_inter [CompactSpace G] (H : Subgroup G) (closed : IsClosed (H : Set G)) :
    (⋂ j, (periodLevel H j : Set G)) = (H : Set G) := by
  have h (j : ℕ) : (periodLevel H j : Set G) = thickening H (periodReduction G j).ker := by
    ext x
    change (∃ y ∈ H, periodReduction G j y = periodReduction G j x) ↔
      ∃ y ∈ H, periodReduction G j (y⁻¹ * x) = 1
    simp only [map_mul, map_inv, inv_mul_eq_one]
  simp_rw [h]
  exact thickening_inter H (fun j => (periodReduction G j).ker) closed
    (fun j => (reduceAt_closed Γ j 1).preimage continuous_subtype_val)
    (fun _ _ h _ hx => reduceAt_anti Γ h hx)
    (fun x hx => Subtype.ext (reduceAt_sep Γ x.val hx))

theorem period_open (H : Subgroup G) (j : ℕ) : IsOpen (periodLevel H j : Set G) := by
  apply (periodLevel H j).isOpen_of_isClosed_of_finiteIndex
  have hr : (periodLevel H j : Set G) =
      ⋃ y ∈ (H.map (periodReduction G j) : Set _), {x | periodReduction G j x = y} := by
    ext x
    simp [periodLevel, eq_comm]
  rw [hr]
  exact (Set.toFinite _).isClosed_biUnion fun y _ =>
    (reduceAt_closed Γ j y).preimage continuous_subtype_val

theorem ResolutionTower.ofCongruencePeriod
     (P : ℕ → ℝ → Prop)
    [CompactSpace G] [SecondCountableTopology G] [ZeroDimensionalSpace G]
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] [SecondCountableTopology ℚ_[p]]
    {A L V : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [LieRing L] [LieAlgebra ℚ L] [IsSemisimple ℚ L]
  [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]
  [LieRing V] [LieAlgebra ℚ_[p] V] [IsSemisimple ℚ_[p] V] [Module.Finite ℚ_[p] V]

(ρ : ↥G →* Aˣ) (he : Topology.IsEmbedding (fun g => (ρ g : A)))
    (hr : 0 < (expSeries ℚ_[p] A).radius)
    (H : Subgroup G) 
    (closed : IsClosed (H : Set G))
    (u : V →ₗ[ℚ_[p]] A) (br : ∀ x y, u ⁅x,y⁆ = u x * u y - u y * u x)
    (range : LinearMap.range u = curveSpace ℚ_[p] ρ ⊤)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (span : Submodule.span ℚ_[p] (Set.range f) = curveSpace ℚ_[p] ρ ⊤)
    (dense : Dense {g : G | ∃ a : L ≃ₗ⁅ℚ⁆ L, ∀ x, f (a x) = adjointMatrix ρ g (f x)})
    
    (models : ∀ᶠ b in atTop, PeriodCoverModel (p := p) (periodLevel H) b ρ
      (rationalCore p ρ H f hbr span) f P) : ResolutionTower p (periodLevel H) P := by
  exact ResolutionTower.ofPeriod p (periodLevel H) P ρ he hr H (period_inter H closed)
    u br range f hbr span dense (period_open H) models

end Q473Plus.Volume

