import TowerBranches

namespace Q473Plus.Cad

/- X carries the topology of the inverse image of one boundary divisor.
The branch through a point is unique on the local Kummer chart. -/
theorem tower_vol24_branch_split {X C : Type} [TopologicalSpace X] [Finite C]
    (branch : C → Set X) (closed : ∀ c, IsClosed (branch c))
    (chart : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃! c : C, ∃ y ∈ U, y ∈ branch c)
    (cover : ∀ x : X, ∃ c, x ∈ branch c) (marked : Finset C) :
    let M := {x : X | ∃ c ∈ marked, x ∈ branch c}
    let N := {x : X | ∃ c : C, c ∉ marked ∧ x ∈ branch c}
    IsClopen M ∧ IsClopen N ∧ Mᶜ = N ∧ Disjoint M N ∧ M ∪ N = Set.univ := by
  classical
  intro M N
  have unique : ∀ x : X, ∀ i j, x ∈ branch i → x ∈ branch j → i = j := by
    intro x i j hi hj
    obtain ⟨U, _, hx, c, _, only⟩ := chart x
    exact (only i ⟨x, hx, hi⟩).trans (only j ⟨x, hx, hj⟩).symm
  have closedPart (p : C → Prop) : IsClosed {x : X | ∃ c, p c ∧ x ∈ branch c} := by
    have eq : {x : X | ∃ c, p c ∧ x ∈ branch c} =
        ⋃ c : {c // p c}, branch c.val := by
      ext x
      constructor
      · rintro ⟨c, hc, hx⟩
        exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hx⟩
      · intro hx
        obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hx
        exact ⟨c.val, c.property, hc⟩
    rw [eq]
    exact isClosed_iUnion_of_finite (fun c => closed c.val)
  have cm : IsClosed M := closedPart (fun c => c ∈ marked)
  have cn : IsClosed N := closedPart (fun c => c ∉ marked)
  have eq : Mᶜ = N := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := cover x
      exact ⟨c, fun h => hx ⟨c, h, hc⟩, hc⟩
    · rintro ⟨c, hn, hc⟩ ⟨i, hi, hxi⟩
      exact hn ((unique x i c hxi hc) ▸ hi)
  have om : IsOpen M := isClosed_compl_iff.mp (eq.symm ▸ cn : IsClosed Mᶜ)
  have on' : IsOpen N := eq ▸ cm.isOpen_compl
  refine ⟨?_, ?_, eq, ?_, ?_⟩
  · constructor <;> assumption
  · constructor <;> assumption
  · rw [← eq]
    exact disjoint_compl_right
  · rw [← eq]
    exact Set.union_compl_self M

#print axioms tower_vol24_branch_split
end Q473Plus.Cad
