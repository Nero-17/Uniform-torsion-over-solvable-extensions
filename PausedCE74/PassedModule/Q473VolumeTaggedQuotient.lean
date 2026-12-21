import Q473VolumeAtlasTaggedImage

open Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

variable {A I C : Type} [AddCommGroup A] [Module ℂ A]
    {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)] [∀ i, IsDomain (R i)]
    {chart : ∀ i, A →ₗ[ℂ] R i} {x : ∀ i, R i} {m : ℕ}
    (B : BoundaryAtlas chart x m) (tag : I → Option C)
    (apart : ∀ o, tag (B.left o) ≠ tag (B.right o) → IsUnit (B.F o (x (B.left o))))
    (c : C)

noncomputable def volumeTaggedQuotientEquiv :
    (B.sections ⧸ LinearMap.ker (volumeBranchRestriction B.sections tag c)) ≃ₗ[ℂ]
      LinearMap.range (volumeChartProjection B.sections tag (volumeAtlasMaskStable B tag apart) c) :=
  (volumeBranchRestriction B.sections tag c).quotKerEquivRange.trans
    (volumeChartRangeEquiv B.sections tag (volumeAtlasMaskStable B tag apart) c).symm

theorem volumeTaggedQuotient_finrank :
    Module.finrank ℂ (B.sections ⧸ LinearMap.ker (volumeBranchRestriction B.sections tag c)) =
      Module.finrank ℂ (LinearMap.range
        (volumeChartProjection B.sections tag (volumeAtlasMaskStable B tag apart) c)) :=
  (volumeTaggedQuotientEquiv B tag apart c).finrank_eq

theorem volumeTaggedQuotient_ker (a : B.sections) :
    a ∈ LinearMap.ker (volumeBranchRestriction B.sections tag c) ↔
      ∀ j, tag j = some c → a.val j = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h j hj
    exact congrFun h ⟨j,hj⟩
  · intro h
    funext j
    exact h j.val j.property

end Q473Plus.Cad
