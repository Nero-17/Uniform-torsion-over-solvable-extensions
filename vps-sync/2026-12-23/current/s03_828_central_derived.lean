import Mathlib

namespace Q473.CE74.Central828
open scoped commutatorElement

variable {G : Type*} [Group G]

theorem central_commutator (B C : Subgroup G) (hc : C ≤ Subgroup.center G) :
    ⁅B ⊔ C, B ⊔ C⁆ = ⁅B, B⁆ := by
  letI : C.Normal := Subgroup.normal_of_le_center hc
  refine le_antisymm (Subgroup.commutator_le.mpr ?_)
    (Subgroup.commutator_mono le_sup_left le_sup_left)
  intro x hx y hy
  obtain ⟨b, hb, c, hcm, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
  obtain ⟨d, hd, e, hem, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hy
  have h₁ : ⁅c, d * e⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (hc hcm) (d * e)).symm
  have h₂ : ⁅b, e⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (hc hem) b)
  rw [commutatorElement_mul_left_eq_conj_mul, h₁, mul_one, mul_inv_cancel, one_mul,
    commutatorElement_mul_right_eq_mul_conj, h₂, mul_one, mul_assoc, mul_inv_cancel, mul_one]
  exact Subgroup.commutator_mem_commutator hb hd

variable [TopologicalSpace G] [IsTopologicalGroup G]

noncomputable def closedDerived (B : Subgroup G) : ℕ → Subgroup G
  | 0 => B
  | n + 1 => ⁅closedDerived B n, closedDerived B n⁆.topologicalClosure

theorem central_closedDerived (B C : Subgroup G) (hc : C ≤ Subgroup.center G) (n : ℕ) :
    closedDerived (B ⊔ C) (n + 1) = closedDerived B (n + 1) := by
  induction n with
  | zero => simp only [closedDerived, central_commutator B C hc]
  | succ n ih =>
    exact congrArg (fun H : Subgroup G => ⁅H, H⁆.topologicalClosure) ih

end Q473.CE74.Central828
