import Q473VolumeMatchingPowerUpper
namespace Q473Plus.Cad
variable {I C : Type} {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    (S : Submodule ℂ (∀ i, R i)) (tag : I → Option C) (x : ∀ i, R i) (e : C → ℕ)
noncomputable def volumeMarkedPowerProjection (c : C) :=
  volumePowerChartMap (volumeMatchedCoordinate S tag c) (fun i => x i.val) (e c)

theorem volumeMarkedPowerKernel (c : C)
    (nil : ∀ i, tag i = some c → x i ^ e c = 0) :
    LinearMap.ker (volumeMarkedPowerProjection S tag x e c) =
    LinearMap.ker (volumeBranchRestriction S tag c) := by
  apply Submodule.ext
  intro a
  rw [LinearMap.mem_ker, LinearMap.mem_ker, funext_iff, funext_iff]
  apply forall_congr'
  intro i
  change ((Ideal.span ({x i.val ^ e c} : Set (R i.val))).restrictScalars ℂ).mkQ
    (a.val i.val) = 0 ↔ a.val i.val = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change a.val i.val ∈ Ideal.span ({x i.val ^ e c} : Set (R i.val)) ↔ _
  rw [Ideal.mem_span_singleton, nil i.val i.property, zero_dvd_iff]

theorem volumeMarkedJointKernel (s : Finset C)
    (nil : ∀ c ∈ s, ∀ i, tag i = some c → x i ^ e c = 0) :
    LinearMap.ker (LinearMap.pi (fun c : ↥s => volumeMarkedPowerProjection S tag x e c.val)) =
    LinearMap.ker (LinearMap.pi (fun c : ↥s => volumeBranchRestriction S tag c.val)) := by
  apply Submodule.ext
  intro a
  rw [LinearMap.mem_ker, LinearMap.mem_ker, funext_iff, funext_iff]
  apply forall_congr'
  intro c
  change volumeMarkedPowerProjection S tag x e c.val a = 0 ↔
    volumeBranchRestriction S tag c.val a = 0
  rw [← LinearMap.mem_ker, ← LinearMap.mem_ker,
    volumeMarkedPowerKernel S tag x e c.val (nil c.val c.property)]

noncomputable def volumeMarkedJointEquiv (s : Finset C)
    (nil : ∀ c ∈ s, ∀ i, tag i = some c → x i ^ e c = 0) :
    LinearMap.range (LinearMap.pi (fun c : ↥s => volumeMarkedPowerProjection S tag x e c.val)) ≃ₗ[ℂ]
    LinearMap.range (LinearMap.pi (fun c : ↥s => volumeBranchRestriction S tag c.val)) := by
  let f := LinearMap.pi (fun c : ↥s => volumeMarkedPowerProjection S tag x e c.val)
  let g := LinearMap.pi (fun c : ↥s => volumeBranchRestriction S tag c.val)
  have he : LinearMap.ker f = LinearMap.ker g := volumeMarkedJointKernel S tag x e s nil
  have eqv : (S ⧸ LinearMap.ker f) ≃ₗ[ℂ] (S ⧸ LinearMap.ker g) := by
    rw [he]
    exact LinearEquiv.refl ℂ _
  exact f.quotKerEquivRange.symm.trans (eqv.trans g.quotKerEquivRange)
end Q473Plus.Cad
