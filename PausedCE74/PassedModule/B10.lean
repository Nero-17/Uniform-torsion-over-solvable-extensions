import TateGeo139
import TateGeo140

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    {p : ℕ} [Fact p.Prime]

theorem residue_ext_B10 (x y : geometricTate U.variety p) :
    (∀ n, residuePointEquiv U (x.val n).val =
      residuePointEquiv U (y.val n).val) ↔ x = y := by
  constructor
  · intro h
    apply Subtype.ext
    funext n
    exact Subtype.ext ((residuePointEquiv U).injective (h n))
  · rintro rfl n
    rfl

theorem residue_comparison_B10 (x : geometricTate U.variety p)
    (y : geometricTate A p)
    (h : ∀ n, (y.val n).val = residuePointEquiv U (x.val n).val) :
    ∀ z : geometricTate A p,
      (∀ n, (z.val n).val = residuePointEquiv U (x.val n).val) → z = y := by
  intro z hz
  apply Subtype.ext
  funext n
  exact Subtype.ext ((hz n).trans (h n).symm)

theorem frame_witness_ext_B10 {g : ℕ}
    (w : geometricTate U.variety p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]))
    (x y : FourPairs (Fin (2*g)) → ℤ_[p]) :
    (∀ n, residuePointEquiv U ((w.symm x).val n).val =
      residuePointEquiv U ((w.symm y).val n).val) ↔ x = y :=
  (residue_ext_B10 U (w.symm x) (w.symm y)).trans w.symm.injective.eq_iff

theorem compatible_ext_B10 (q : ℕ)
    (x y : {z : (n : ℕ) → ↥(division U.variety.Points (q^n)) //
      ∀ n, (z n).val = q • (z (n+1)).val}) :
    (∀ n, (compatibleResidue140 U q x).val n =
      (compatibleResidue140 U q y).val n) ↔ x = y := by
  constructor
  · intro h
    apply Subtype.ext
    funext n
    exact (residueLevel138 U (q^n)).injective (h n)
  · rintro rfl n
    rfl

end Q473Plus
