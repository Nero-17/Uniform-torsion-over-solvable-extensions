import Mathlib
open Module Filter
namespace Q473Plus.Cad
theorem volume_marked_intersection {K V I : Type*} [Field K]
    [AddCommGroup V] [Module K V] {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (res : ∀ i, V →ₗ[K] W i) (vanish : I → V → Prop)
    (localCriterion : ∀ i x, res i x = 0 ↔ vanish i x) :
    LinearMap.ker (LinearMap.pi res) = ⨅ i, LinearMap.ker (res i) ∧
    ∀ x, x ∈ LinearMap.ker (LinearMap.pi res) ↔ ∀ i, vanish i x := by
  have h (x : V) : x ∈ LinearMap.ker (LinearMap.pi res) ↔ ∀ i, res i x = 0 := by
    rw [LinearMap.mem_ker]
    exact ⟨fun e i => congrFun e i, fun e => funext e⟩
  constructor
  · ext x
    rw [h, Submodule.mem_iInf]
    exact forall_congr' fun i => LinearMap.mem_ker.symm
  · intro x
    rw [h]
    exact forall_congr' fun i => localCriterion i x

theorem volume_simultaneous_codim {V I : Type} [Fintype I]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (res : ∀ i, V →ₗ[ℂ] W i) :
    finrank ℂ (LinearMap.range (LinearMap.pi res)) ≤
      ∑ i, finrank ℂ (LinearMap.range (res i)) := by
  let f := LinearMap.pi (fun i => (res i).rangeRestrict)
  have eq : LinearMap.ker (LinearMap.pi res) = LinearMap.ker f := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro h
      funext i
      exact Subtype.ext (congrFun h i)
    · intro h
      funext i
      exact congrArg Subtype.val (congrFun h i)
  have h := (LinearMap.pi res).finrank_range_add_finrank_ker
  rw [eq] at h
  have ha := f.finrank_range_add_finrank_ker
  have hb := (LinearMap.range f).finrank_le
  rw [Module.finrank_pi_fintype] at hb
  omega
end Q473Plus.Cad
