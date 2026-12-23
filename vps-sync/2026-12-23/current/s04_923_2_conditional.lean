import Mathlib

namespace Q473.CE74.PointBound923

variable {K A I : Type*} [Field K] [CommRing A] [Algebra K A]
    (ev : I → A →ₐ[K] K) (sep : Function.Injective ev)

include sep in
theorem separate {i j : I} (h : i ≠ j) :
    ∃ a : A, ev i a = 1 ∧ ev j a = 0 := by
  have hn : ∃ x, ev i x ≠ ev j x := by
    by_contra! he
    exact h (sep (AlgHom.ext he))
  obtain ⟨x, hx⟩ := hn
  refine ⟨algebraMap K A (ev i x - ev j x)⁻¹ * (x - algebraMap K A (ev j x)), ?_, ?_⟩
  · simp [inv_mul_cancel₀ (sub_ne_zero.mpr hx)]
  · simp

include sep in
theorem coprime {i j : I} (h : i ≠ j) :
    RingHom.ker (ev i).toRingHom ⊔ RingHom.ker (ev j).toRingHom = ⊤ := by
  obtain ⟨a, hi, hj⟩ := separate ev sep h
  apply top_unique
  intro x _
  rw [← mul_one x]
  apply Ideal.mul_mem_left
  exact Submodule.mem_sup.mpr ⟨1-a, RingHom.mem_ker.mpr (by simp [hi]),
    a, RingHom.mem_ker.mpr (by simpa using hj), sub_add_cancel 1 a⟩

def evaluation : A →ₗ[K] (I → K) :=
  LinearMap.pi fun i => (ev i).toLinearMap

variable [Fintype I]

include sep in
theorem onto : Function.Surjective (evaluation ev) := by
  classical
  have delta : ∀ i : I, ∃ a : A, ∀ k : I, ev k a = if i = k then 1 else 0 := by
    intro i
    have H : ∀ j : I, ∃ a : A, ev i a = 1 ∧ (i ≠ j → ev j a = 0) := by
      intro j
      by_cases hij : i = j
      · exact ⟨1, map_one _, fun h => (h hij).elim⟩
      obtain ⟨a, ha, hb⟩ := separate ev sep hij
      exact ⟨a, ha, fun _ => hb⟩
    choose f hf hg using H
    refine ⟨∏ j, f j, fun k => ?_⟩
    rw [map_prod]
    split_ifs with he
    · subst k
      simp [hf]
    · exact Finset.prod_eq_zero (Finset.mem_univ k) (hg k he)
  choose f hf using delta
  intro y
  refine ⟨∑ i, algebraMap K A (y i) * f i, ?_⟩
  funext k
  change ev k (∑ i, algebraMap K A (y i) * f i) = y k
  simp [map_sum, hf]

include sep in
theorem point_bound [FiniteDimensional K A] :
    Fintype.card I ≤ Module.finrank K A := by
  simpa using LinearMap.finrank_le_finrank_of_surjective (onto ev sep)

theorem unit_ideal (J : Ideal A) (hJ : J = ⊤)
    (vanish : ∀ i, ∀ a ∈ J, ev i a = 0) : Fintype.card I = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun i => one_ne_zero ((map_one (ev i)).symm.trans (vanish i 1 (by simp [hJ])))⟩

end Q473.CE74.PointBound923