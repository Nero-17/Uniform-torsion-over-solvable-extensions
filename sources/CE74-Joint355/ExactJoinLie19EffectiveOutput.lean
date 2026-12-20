import ExactJoinLie19PrimaryPrecision
import Q473Plus.Lie.EffectiveOutput

namespace Q473Plus.Lie
open Q473.ModelBridge Q473.PrimeBridge Grid.Model Greenberg Q473.Main Q473.Fields Q473.Variety

variable (theory : ∀ r, Decomposition r)
    (C : ℕ → ℕ → ℕ) (D g d : ℕ)

def greenberg_layerBound (h : ℕ) : ℕ :=
  torsionBound g (primeCutoff C D g d) (Grid.Model.greenbergPrimaryExponent theory C D g d h)

def greenberg_growthCoefficient : ℕ :=
  2*g*greenbergFastBound theory (2*g) *
    ∑ p ∈ (Finset.range (primeCutoff C D g d+1)).filter Nat.Prime,
      primaryDepth C D g d p * Nat.clog 2 p

theorem greenberg_layerBound_growth (h : ℕ) :
    greenberg_layerBound theory C D g d h ≤ 2^(greenberg_growthCoefficient theory C D g d * 2^h) := by
  unfold greenberg_layerBound torsionBound greenberg_growthCoefficient Grid.Model.greenbergPrimaryExponent
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro p _
  calc
    _ ≤ (2 ^ Nat.clog 2 p) ^ (2*g*(greenbergFastBound theory (2*g)*primaryDepth C D g d p*2^h)) :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) p) _
    _ = _ := by rw [← pow_mul]; congr 1; ring

theorem greenberg_effective_output (analytic : Q473.ModelBridge.GeometricUniformisation)
    (ps : Supported g d (primeCutoff C D g d))
    (localBound : ∀ h p, p.Prime → p ≤ primeCutoff C D g d →
      Primary g d p h (Grid.Model.greenbergPrimaryExponent theory C D g d h p))
    (i : Member g d) :
    (∀ p : ℕ, p.Prime → primeCutoff C D g d < p →
      ∀ x : i.variety.fieldPoints (solvableClosure i.K), p • x = 0 → x = 0) ∧
    ∀ h, Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
      Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤ greenberg_layerBound theory C D g d h ∧
      greenberg_layerBound theory C D g d h ≤ 2^(greenberg_growthCoefficient theory C D g d * 2^h) := by
  constructor
  · intro p hp large x hx
    apply i.variety.toGeometric_injective (solvableClosure i.K)
    rw [map_zero]
    by_contra nz
    have mem := (i.variety.toGeometric_mem_torsionOver_iff _ x).mpr ⟨p,hp.pos,hx⟩
    obtain ⟨h,fix⟩ := solvable_fixes_point i.variety _ (i.variety.point_stabilizer_isOpen _) mem
    exact (not_le.mpr large) (ps i p hp _ nz (by rw [← map_nsmul,hx,map_zero]) h fix)
  · intro h
    have comparison : ComplexComparison g d := by
      intro j
      obtain ⟨ι,e,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 j.K).1 j.variety
      exact ⟨ι,⟨e⟩⟩
    obtain ⟨fin,bound⟩ := torsionBound_spec _ ps (localBound h)
      (division_card_from_complex comparison) i
    let e := i.variety.fieldTorsionEquiv (solvableLayer i.K h)
    exact ⟨Finite.of_injective e e.injective,(Nat.card_congr e.toEquiv).trans_le bound,
      greenberg_layerBound_growth theory C D g d h⟩
end Q473Plus.Lie

