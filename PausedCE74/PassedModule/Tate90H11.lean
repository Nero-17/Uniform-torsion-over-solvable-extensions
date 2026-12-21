import TateGeo144
import Tate80F11

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree Matrix

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (D W : PullbackModel A (residueSpecMap K L))

theorem compareCanonicalH11 (T) (x : W.variety.sections T) :
    fiberSections52A1 A D.variety (canonicalArrow144 D) T ((compareF11 D W).app T x) =
      fiberSections52A1 A W.variety (canonicalArrow144 W) T x := by
  rw [canonicalEval144, canonicalEval144]
  exact (D.eval T).apply_symm_apply (W.eval T x)

theorem compareCanonicalInverseH11 (x : D.variety.Points) :
    (compareF11 W D).pts x =
      (fiberSections52A1 A W.variety (canonicalArrow144 W) (geometricSpec L)).symm
        (fiberSections52A1 A D.variety (canonicalArrow144 D) (geometricSpec L) x) := by
  apply (fiberSections52A1 A W.variety (canonicalArrow144 W) (geometricSpec L)).injective
  rw [Equiv.apply_symm_apply]
  exact compareCanonicalH11 W D (geometricSpec L) x

theorem canonicalLatticeH11 {g p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    (dim : A.dim = 8*g) :
    ∃ b : geometricTate W.variety p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
      (∀ x : D.variety.Points, (compareF11 W D).pts x =
        (fiberSections52A1 A W.variety (canonicalArrow144 W) (geometricSpec L)).symm
          (fiberSections52A1 A D.variety (canonicalArrow144 D) (geometricSpec L) x)) ∧
      (∀ s : Gal L, ∀ x, b.symm ((zarhinAction analytic p A dim
        (residueRestriction K L s)).val *ᵥ x) = primaryGaloisRep W.variety p s (b.symm x)) ∧
      ∀ H : Subgroup (Gal L), ∀ x,
        (∀ s ∈ H, primaryGaloisRep W.variety p s (b.symm x) = b.symm x) ↔
        (∀ s ∈ H, (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ x = x) := by
  obtain ⟨b, _, hi⟩ := latticeF11 (p := p) analytic dim D W
  refine ⟨b, compareCanonicalInverseH11 D W, hi, ?_⟩
  intro H x
  refine forall_congr' fun s => forall_congr' fun _ => ?_
  rw [← hi, b.symm.injective.eq_iff]

end Q473Plus.Effect.RankTables
