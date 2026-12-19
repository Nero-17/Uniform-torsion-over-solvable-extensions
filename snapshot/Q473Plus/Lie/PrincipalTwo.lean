import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.GroupTheory.Index

namespace Q473Plus
open Matrix
variable (p n : ℕ) [Fact p.Prime] (H : Subgroup (GeneralLinearGroup (Fin n) ℤ_[p]))
noncomputable def principalTwo := H ⊓ (GeneralLinearGroup.map (PadicInt.toZModPow (p:=p) 2)).ker

theorem principalTwo_index : (principalTwo p n H).relIndex H ≤ p^(2*n^2) := by
  rw [principalTwo,Subgroup.inf_relIndex_left,Subgroup.relIndex_ker]
  refine (Nat.card_le_card_of_injective
    (fun x : ↥(H.map (GeneralLinearGroup.map (PadicInt.toZModPow (p:=p) 2))) => x.val.val)
    (fun _ _ h => Subtype.ext (Units.ext h))).trans ?_
  change Nat.card (Fin n → Fin n → ZMod (p^2)) ≤ _
  rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card,← pow_mul,← pow_mul]
  exact le_of_eq (by ring)

theorem principalTwo_iff (g : H) :
    g ∈ (principalTwo p n H).subgroupOf H ↔ ∀ i j : Fin n,
      (p : ℤ_[p])^2 ∣ g.val.val i j - (1 : Matrix (Fin n) (Fin n) ℤ_[p]) i j := by
  change (g.val ∈ H ∧ GeneralLinearGroup.map (PadicInt.toZModPow (p:=p) 2) g.val = 1) ↔ _
  rw [and_iff_right g.property]
  simp only [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero]
  rw [← map_one (GeneralLinearGroup.map (n:=Fin n) (PadicInt.toZModPow (p:=p) 2))]
  exact ⟨fun h i j => congrArg (fun a : GL (Fin n) (ZMod (p^2)) => a.val i j) h,
    fun h => Units.ext (Matrix.ext h)⟩

theorem principalTwo_div (g : principalTwo p n H) :
    ∃ a : Matrix (Fin n) (Fin n) ℤ_[p], g.val.val - 1 = (p : ℤ_[p])^2 • a := by
  have h := (principalTwo_iff p n H ⟨g.val,g.property.1⟩).mp g.property
  choose a ha using h
  exact ⟨Matrix.of a, Matrix.ext ha⟩

theorem principalTwo_open : IsOpen ((principalTwo p n H).subgroupOf H : Set H) := by
  have he : ((principalTwo p n H).subgroupOf H : Set H) =
      ⋂ i : Fin n, ⋂ j : Fin n, (fun g : H => g.val.val i j) ⁻¹'
        Metric.closedBall ((1 : Matrix (Fin n) (Fin n) ℤ_[p]) i j) ((p : ℝ)^(-(2 : ℤ))) := by
    ext g
    simp only [Set.mem_iInter,Set.mem_preimage,Metric.mem_closedBall,dist_eq_norm]
    rw [SetLike.mem_coe,principalTwo_iff]
    simp only [← Ideal.mem_span_singleton,← PadicInt.norm_le_pow_iff_mem_span_pow]
    norm_num
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  have hp : 0 < p := Nat.Prime.pos (Fact.out : Nat.Prime p)
  have hn : (p : ℝ)^(-(2 : ℤ)) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hp.ne')
  have hc : Continuous (fun g : H => g.val.val) := Units.continuous_val.comp continuous_subtype_val
  exact (IsUltrametricDist.isOpen_closedBall _ hn).preimage
    (continuous_apply j |>.comp ((continuous_apply i).comp (show Continuous (fun g : H => (g.val.val : Fin n → Fin n → ℤ_[p])) from hc)))
end Q473Plus
