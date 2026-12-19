import Mathlib

/-! The full mod-five image has no nonzero vector fixed by any derived subgroup. -/

namespace Q473.Division

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The negative identity belongs to every term of the derived series of
the full linear group, since it lies in the perfect special linear group. -/
theorem neg_one_mem_derived_full_five (h : ℕ) :
    (-1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5)) ∈
      Subgroup.derivedSeries (Matrix.GeneralLinearGroup (Fin 2) (ZMod 5)) h := by
  have : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) :=
    ⟨Matrix.SL2.commutator_eq_top (a := (2 : ZMod 5)) (by decide) (by decide)⟩
  refine Subgroup.map_derivedSeries_le_derivedSeries
    (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := ZMod 5)) h ?_
  refine ⟨⟨-1, by simp [Matrix.det_fin_two]⟩, ?_, ?_⟩
  · rw [Group.IsPerfect.derivedSeries_eq_top]
    exact Subgroup.mem_top _
  · exact Units.ext rfl

/-- A surjective representation modulo five in dimension two has zero fixed
space on each derived subgroup, including the zeroth term. -/
theorem eq_zero_of_fixed_by_derived_full_five {G : Type*} [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 5))
    (hρ : Function.Surjective ρ) (h : ℕ) (v : Fin 2 → ZMod 5)
    (hfix : ∀ g ∈ Subgroup.derivedSeries G h, (ρ g).val.mulVec v = v) :
    v = 0 := by
  obtain ⟨g, hg, he⟩ :=
    Subgroup.derivedSeries_le_map_derivedSeries hρ h (neg_one_mem_derived_full_five h)
  have hv := hfix g hg
  rw [he] at hv
  change (-(1 : Matrix (Fin 2) (Fin 2) (ZMod 5))).mulVec v = v at hv
  rw [Matrix.neg_mulVec, Matrix.one_mulVec] at hv
  funext i
  have hi : -(v i) = v i := congrFun hv i
  have hz : (2 : ZMod 5) * v i = 0 := by
    rw [two_mul]
    exact (congrArg (fun x => x + v i) hi.symm).trans (neg_add_cancel _)
  exact (mul_eq_zero.mp hz).resolve_left (by decide)

end Q473.Division
