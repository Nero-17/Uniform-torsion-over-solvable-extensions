import Mathlib

namespace Q473Plus.Cad
open scoped Classical

variable {J C : Type} {F : J → Type} [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)]
    (S : Submodule ℂ (∀ j, F j)) (tag : J → Option C)
    (stable : ∀ (c : C) (a : S), (fun j => if tag j = some c then a.val j else 0) ∈ S)

noncomputable def volumeChartProjection (c : C) : Module.End ℂ S where
  toFun a := ⟨_, stable c a⟩
  map_add' a b := by
    apply Subtype.ext
    funext j
    change (if tag j = some c then a.val j + b.val j else 0) =
      (if tag j = some c then a.val j else 0) + (if tag j = some c then b.val j else 0)
    split <;> simp
  map_smul' r a := by
    apply Subtype.ext
    funext j
    change (if tag j = some c then r • a.val j else 0) =
      r • (if tag j = some c then a.val j else 0)
    split <;> simp

theorem volumeChartProjection_orthogonal (s : Finset C) (y z : ↥s) (h : y ≠ z) (a : S) :
    volumeChartProjection S tag stable y.val (volumeChartProjection S tag stable z.val a) = 0 := by
  apply Subtype.ext
  funext j
  change (if tag j = some y.val then (if tag j = some z.val then a.val j else 0) else 0) = 0
  by_cases hy : tag j = some y.val
  · have hz : tag j ≠ some z.val := fun hz => h (Subtype.ext (Option.some.inj (hy.symm.trans hz)))
    simp [hz]
  · simp [hy]

theorem volumeChartProjection_total (s : Finset C)
    (support : ∀ (a : S) j, a.val j ≠ 0 → ∃ y : ↥s, tag j = some y.val) (a : S) :
    (∑ y : ↥s, volumeChartProjection S tag stable y.val a) = a := by
  apply Subtype.ext
  funext j
  rw [Submodule.coe_sum, Finset.sum_apply]
  change (∑ y : ↥s, if tag j = some y.val then a.val j else 0) = a.val j
  by_cases ha : a.val j = 0
  · simp [ha]
  obtain ⟨y,hy⟩ := support a j ha
  rw [Finset.sum_eq_single y]
  · exact if_pos hy
  · intro z _ hz
    exact if_neg (fun h => hz (Subtype.ext (Option.some.inj (h.symm.trans hy))))
  · simp

end Q473Plus.Cad
