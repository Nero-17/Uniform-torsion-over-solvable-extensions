import Mathlib

namespace Q473.CE74.ChartZero907
open Set
variable {X I K : Type*} [TopologicalSpace X] [IrreducibleSpace X] [Field K]

def vanishing (U : I → Set X) (s : I → X → K) : Set X :=
  (⋃ i, {x | x ∈ U i ∧ s i x ≠ 0})ᶜ

theorem proper_union (U : I → Set X) (s : I → X → K)
    (ho : ∀ i, IsOpen {x | x ∈ U i ∧ s i x ≠ 0})
    (transition : ∀ i j x, x ∈ U i → x ∈ U j → ∃ u : Kˣ, s i x = ↑u * s j x)
    (nz : ∃ i x, x ∈ U i ∧ s i x ≠ 0)
    (Z : Set X) (hc : IsClosed Z) (hp : Z ≠ univ) :
    (∀ i x, x ∈ U i → (x ∈ vanishing U s ↔ s i x = 0)) ∧
    IsClosed (Z ∪ vanishing U s) ∧ Z ∪ vanishing U s ≠ univ := by
  have op := isOpen_iUnion ho
  refine ⟨?_, hc.union op.isClosed_compl, ?_⟩
  · intro i x hi
    constructor
    · intro hv
      by_contra hn
      exact hv (mem_iUnion.mpr ⟨i, hi, hn⟩)
    · intro hz h
      obtain ⟨j, hj, hn⟩ := mem_iUnion.mp h
      obtain ⟨u, hu⟩ := transition j i x hj hi
      exact hn (by rw [hu, hz, mul_zero])
  · obtain ⟨i, x, hx, hne⟩ := nz
    obtain ⟨y, hy⟩ : Zᶜ.Nonempty := by
      by_contra h
      apply hp
      exact eq_univ_of_forall fun z => by
        by_contra hz
        exact h ⟨z, hz⟩
    obtain ⟨z, _, hz, hw⟩ := PreirreducibleSpace.isPreirreducible_univ Zᶜ (⋃ j, {t | t ∈ U j ∧ s j t ≠ 0}) hc.isOpen_compl op
      ⟨y, mem_univ _, hy⟩ ⟨x, mem_univ _, mem_iUnion.mpr ⟨i, hx, hne⟩⟩
    intro he
    have h : z ∈ Z ∪ vanishing U s := he.symm ▸ mem_univ z
    exact h.elim (fun hZ => hz hZ) (fun hv => hv hw)

end Q473.CE74.ChartZero907
