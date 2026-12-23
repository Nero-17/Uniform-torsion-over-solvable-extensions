import Mathlib

namespace Q473.IdealCross
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
variable (A B : LieIdeal K L)

theorem cross_zero (h : IsCompl A B) (b a : L) (hb : b ∈ B) (ha : a ∈ A) :
    ⁅b,a⁆ = 0 := by
  have hz : ⁅b,a⁆ ∈ A ⊓ B :=
    by
      refine ⟨A.lie_mem ha, ?_⟩
      rw [← lie_skew, ← neg_lie]
      exact B.lie_mem hb
  rw [h.inf_eq_bot] at hz
  exact (LieSubmodule.mem_bot _).mp hz

theorem image_eq (h : IsCompl A B) :
    Set.range (fun x : L => LieModule.toEnd K L A x) =
    Set.range (fun a : A => LieModule.toEnd K A A a) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    have hx : x ∈ A ⊔ B := by
      rw [h.sup_eq_top]
      exact LieSubmodule.mem_top _
    rw [LieSubmodule.mem_sup] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    refine ⟨⟨a, ha⟩, ?_⟩
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change ⁅a, y.val⁆ = ⁅a + b, y.val⁆
    rw [add_lie, cross_zero A B h b y.val hb y.property, add_zero]
  · rintro _ ⟨a, rfl⟩
    refine ⟨a.val, ?_⟩
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    rfl

end Q473.IdealCross
