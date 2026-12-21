import TateGeo84
import TateGeo56
import TateGeo67
import IRigidGeometricQuot

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Matrix Q473Plus.Effect.RankTables

variable {g d p : ℕ} [Fact p.Prime]

theorem firstPairRightInverse90 (analytic : GeometricUniformisation) (i : Member g d)
    (B : AbelianVariety i.K) (dim : B.dim = i.variety.dim)
    (pair : ↥(division i.variety.Points (p^1)) →+ ↥(division B.Points (p^1)) →+ ZMod (p^1))
    (nondeg : ∀ x, (∀ y, pair x y = 0) → x = 0)
    (w : Matrix (Fin (2*g)) (Fin (2*g)) ℤ_[p])
    (entries : ∀ (x y : Fin (2*g) → ℤ_[p]),
      PadicInt.toZModPow 1 (dotProduct x (w *ᵥ y)) =
        pair (torsionPoint46 i.variety 1
          ((geometricBasis27 i.variety (actualCoordinates analytic p i)).symm x))
          (torsionPoint46 B 1
          ((geometricBasis27 B (partnerCoordinates22 analytic p i B dim)).symm y))) :
    let m := w.map (PadicInt.toZModPow 1)
    (∀ x : Fin (2*g) → ZMod (p^1), (∀ y, dotProduct x (m *ᵥ y) = 0) → x = 0) ∧
      ∃ b : Matrix (Fin (2*g)) (Fin (2*g)) (ZMod (p^1)), m * b = 1 := by
  let m := w.map (PadicInt.toZModPow 1)
  let a := geometricBasis27 i.variety (actualCoordinates analytic p i)
  let b := geometricBasis27 B (partnerCoordinates22 analytic p i B dim)
  have sur : Function.Surjective (torsionPoint46 (p := p) B 1) := by
    intro y
    obtain ⟨q, rfl⟩ := (geometricQuot473 B p 1 analytic).surjective y
    refine Quotient.inductionOn q ?_
    intro z
    exact ⟨z, rfl⟩
  have zero : ∀ x : Fin (2*g) → ZMod (p^1),
      (∀ y, dotProduct x (m *ᵥ y) = 0) → x = 0 := by
    intro x hx
    obtain ⟨v, rfl⟩ := reduce84_surj p x
    have hz : torsionPoint46 i.variety 1 (a.symm v) = 0 := by
      apply nondeg
      intro y
      obtain ⟨z, rfl⟩ := sur y
      have h := entries v (b z)
      change _ = pair (torsionPoint46 i.variety 1 (a.symm v))
        (torsionPoint46 B 1 (b.symm (b z))) at h
      rw [b.symm_apply_apply] at h
      rw [← h]
      simpa only [reduce84, m, Matrix.mulVec, dotProduct, Matrix.map_apply,
        map_sum, map_mul] using hx (reduce84 p (b z))
    have h := (reduce84_kernel i.variety (actualCoordinates analytic p i) (a.symm v)).mpr
      (congrArg (fun z : ↥(division i.variety.Points (p^1)) => z.val) hz)
    change reduce84 p (a (a.symm v)) = 0 at h
    rwa [a.apply_symm_apply] at h
  exact ⟨zero, left_kernel_to_right_inverse67 m zero⟩

end Q473Plus
