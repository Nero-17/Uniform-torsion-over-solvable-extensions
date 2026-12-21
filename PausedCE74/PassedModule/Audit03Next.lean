import Audit03
import Audit05Join
import MetricFactor

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem audit03_marked_fixed_field
    {K : Type} [Field K] [NumberField K] (analytic : GeometricUniformisation)
    {X : AbelianVariety K} (B : BinaryProduct X X)
    (P : BinaryProduct B.variety B.variety) {u : ℕ} (hu : 0 < u)
    (d : ℕ) (small : Module.finrank ℚ K ≤ d)
    (f : P.variety.Points ≃+ P.variety.Points)
    (σ : Field.absoluteGaloisGroup K)
    (fix : σ ∈ metricLevelStabilizer P.variety (3^u))
    (c : ↥(geometricEndRing P.variety))
    (hc : ∀ x, c.val x = f.symm (σ • f (σ⁻¹ • x)))
    (onto : ∀ t : P.variety.Points, ∃ x : P.variety.Points, (3:ℕ) • x = t)
    (descend : ∀ (y : ↥(geometricEndRing P.variety))
      (g : P.variety.Points →+ P.variety.Points),
      (∀ x : P.variety.Points, g ((3:ℕ) • x) = y.val x) → g ∈ geometricEndRing P.variety) :
    Module.finrank ℚ ↥(IntermediateField.fixedField (metricLevelStabilizer P.variety (3^u))) ≤
      d * Nat.card ((Fin (2 * P.variety.dim) → ZMod (3^u)) ≃ₗ[ZMod (3^u)]
        (Fin (2 * P.variety.dim) → ZMod (3^u))) ∧
    ∃ z : ↥(geometricEndRing P.variety), c = 1 + (3:ℕ) • z := by
  refine ⟨audit03_level_degree analytic P.variety (3^u) d small, ?_⟩
  have vanish : ∀ x : P.variety.Points, (3:ℕ) • x = 0 →
      (c - 1 : ↥(geometricEndRing P.variety)).val x = 0 := by
    intro x hx
    have hn : (3:ℕ)^u • x = 0 := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
      rw [hn, pow_succ, mul_smul, hx, smul_zero]
    have hi : σ⁻¹ • x = x :=
      (metricLevelStabilizer P.variety (3^u)).inv_mem fix ⟨x, hn⟩
    have hf : σ • f x = f x := fix ⟨f x, by
      change (3:ℕ)^u • f x = 0
      rw [← map_nsmul, hn, map_zero]⟩
    change c.val x - x = 0
    rw [hc, hi, hf, f.symm_apply_apply, sub_self]
  obtain ⟨z,hz⟩ := geometric_factor_of_descent P.variety 3 onto descend (c - 1) vanish
  refine ⟨z, ?_⟩
  rw [add_comm, ← sub_eq_iff_eq_add]
  refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
  refine (hz x).symm.trans ?_
  rw [map_nsmul]
  simp only [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul] <;> rfl

end Q473Plus.Effect.RankTables

