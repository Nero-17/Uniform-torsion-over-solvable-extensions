import Mathlib

namespace Q473.Kummer473

theorem markedClosedBranches473 {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (C : ι → Set X) (hc : ∀ i, IsClosed (C i))
    (hcov : ∀ x, ∃ i, x ∈ C i)
    (hu : ∀ x i j, x ∈ C i → x ∈ C j → i = j)
    (p : ι → Prop) :
    IsClopen (⋃ i : {i // p i}, C i.val) := by
  classical
  have heq : (⋃ i : {i // p i}, C i.val)ᶜ =
      ⋃ i : {i // ¬ p i}, C i.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hcov x
      have hn : ¬ p i := fun hp =>
        hx (Set.mem_iUnion.mpr ⟨⟨i, hp⟩, hi⟩)
      exact Set.mem_iUnion.mpr ⟨⟨i, hn⟩, hi⟩
    · intro hx hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
      exact i.property ((hu x j.val i.val hj hi) ▸ j.property)
  have hc' : IsClosed (⋃ i : {i // p i}, C i.val) :=
    isClosed_iUnion_of_finite fun i => hc i.val
  have ho : IsOpen (⋃ i : {i // p i}, C i.val) := by
    apply isClosed_compl_iff.mp
    rw [heq]
    exact isClosed_iUnion_of_finite fun i => hc i.val
  constructor <;> assumption

end Q473.Kummer473
