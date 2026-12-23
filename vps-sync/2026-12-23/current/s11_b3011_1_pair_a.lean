import Mathlib

namespace Q473.CE74.Closed3011
open scoped commutatorElement
variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]

def tower (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    ℕ → Subgroup G
  | 0 => ⊤
  | n + 1 => (⁅tower G n, tower G n⁆ : Subgroup G).topologicalClosure

theorem tower_closed (n : ℕ) : IsClosed (tower G n : Set G) := by
  cases n with
  | zero => exact isClosed_univ
  | succ n => exact Subgroup.isClosed_topologicalClosure _

theorem tower_anti : Antitone (tower G) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [tower]
  refine Subgroup.topologicalClosure_minimal _ ?_ (tower_closed n)
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  rw [commutatorElement_def]
  exact (tower G n).mul_mem ((tower G n).mul_mem ((tower G n).mul_mem hx hy)
    ((tower G n).inv_mem hx)) ((tower G n).inv_mem hy)

variable [CompactSpace G] [T2Space H] (f : G →* H) (hf : Continuous f)
include hf

theorem closure_image (A : Subgroup G) :
    A.topologicalClosure.map f = (A.map f).topologicalClosure := by
  apply le_antisymm
  · change Set.image f (closure (A : Set G)) ⊆ closure (Set.image f (A : Set G))
    exact image_closure_subset_closure_image hf
  · refine Subgroup.topologicalClosure_minimal _ (Subgroup.map_mono A.le_topologicalClosure) ?_
    exact (A.isClosed_topologicalClosure.isCompact.image hf).isClosed

theorem derived_image (A : Subgroup G) :
    (⁅A,A⁆ : Subgroup G).topologicalClosure.map f =
      (⁅A.map f,A.map f⁆ : Subgroup H).topologicalClosure := by
  rw [closure_image f hf, Subgroup.map_commutator]

theorem tower_image (surj : Function.Surjective f) (n : ℕ) :
    (tower G n).map f = tower H n := by
  induction n with
  | zero =>
    apply le_antisymm le_top
    intro y _
    obtain ⟨x, rfl⟩ := surj y
    exact ⟨x, Subgroup.mem_top x, rfl⟩
  | succ n ih =>
    rw [tower, tower, derived_image f hf, ih]

theorem inclusions (surj : Function.Surjective f) {i j : ℕ} (h : i ≤ j) :
    (tower G j).map f ≤ (tower G i).map f ∧
      (tower G j).map f = tower H j ∧ (tower G i).map f = tower H i :=
  ⟨Subgroup.map_mono (tower_anti h), tower_image f hf surj j, tower_image f hf surj i⟩

end Q473.CE74.Closed3011
