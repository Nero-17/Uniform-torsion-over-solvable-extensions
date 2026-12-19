import Q473.DepthBridge.Primary
import Q473Plus.Lie.GridMatrix
namespace Q473Plus.Lie.Grid.Model
open Q473.DepthBridge Q473.Limit Matrix
variable {p n : ℕ} [Fact p.Prime]
theorem primitive_fixed_grid (U : Subgroup (GeneralLinearGroup (Fin n) ℤ_[p]))
    {k h : ℕ} (hk : 0 < k) (v : Fin n → ZMod (p ^ k)) (hv : addOrderOf v = p ^ k)
    (fixed : ∀ z ∈ Subgroup.derivedSeries U h,
      (z.val.val.map (PadicInt.toZModPow k)).mulVec v = v) :
    ∃ w : Fin n → ℤ_[p], (∃ i, ¬ (p : ℤ_[p]) ∣ w i) ∧
      ∀ z ∈ Subgroup.derivedSeries U h, ∀ j, (p : ℤ_[p])^k ∣ ((z.val.val *ᵥ w - w) j) := by
  obtain ⟨x,hx,hprim⟩ := exists_primitive_lift p (Fin n) hk v hv
  obtain ⟨w,rfl⟩ := (padicLatticeEquiv p (Fin n)).surjective x
  refine ⟨w,?_,?_⟩
  · by_contra! hall
    apply hprim
    funext i
    change PadicInt.toZModPow 1 (w i) = 0
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one]
    exact hall i
  · intro z hz j
    have e := glReduction_fixed_of_lift p (Fin n) k z.val _ v hx (fixed z hz)
    rw [glAction_transport] at e
    have eq := congrFun e j
    change PadicInt.toZModPow k ((z.val.val *ᵥ w) j) = PadicInt.toZModPow k (w j) at eq
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton] at eq
    exact eq
end Q473Plus.Lie.Grid.Model
