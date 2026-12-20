import IRigidExact

namespace Q473.ITateProd
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

variable (R : Type*) [CommRing R] {M : Type} [AddCommGroup M] [Module R M] {p : ℕ}

set_option maxHeartbeats 1600000 in
noncomputable def levelQuotEquiv
    (h : Function.Surjective (fun x : M => p • x)) (n : ℕ) :
    (tower R p M ⧸ (levelProjection (M := M) R p n).ker) ≃+
      ↥(division M (p ^ n)) :=
  QuotientAddGroup.quotientKerEquivOfSurjective
    (levelProjection (M := M) R p n)
    (levelProjection_surjective (M := M) (p := p) R h n)

@[simp] theorem levelQuotEquiv_mk
    (h : Function.Surjective (fun x : M => p • x)) (n : ℕ) (x : tower R p M) :
    levelQuotEquiv R h n (QuotientAddGroup.mk x) = levelProjection R p n x := by
  rfl

theorem levelProjection_ker_eq_multiples (p n : ℕ) :
    ((levelProjection (M := M) R p n).ker : Set (tower R p M)) =
      Set.range (fun y : tower R p M => (p ^ n : ℕ) • y) := by
  ext x
  exact level_kernel x n

end Q473.ITateProd
