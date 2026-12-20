import Mathlib

namespace Q473Plus.Volume

open Set

variable {X I : Type*} [TopologicalSpace X] [Finite I]

def markedPullbackPart (D : Set X) (C : I → Set X) (m : Set I) : Set D :=
  ⋃ i : m, (Subtype.val : D → X) ⁻¹' C i.val

theorem markedPullbackPart_compl (D : Set X) (C : I → Set X) (m : Set I)
    (cover : ∀ x ∈ D, ∃ i, x ∈ C i)
    (sep : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    (markedPullbackPart D C m)ᶜ = markedPullbackPart D C mᶜ := by
  classical
  ext x
  simp only [markedPullbackPart, mem_compl_iff, mem_iUnion, mem_preimage]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := cover x.val x.property
    exact ⟨⟨i, fun hm => h ⟨⟨i, hm⟩, hi⟩⟩, hi⟩
  · rintro ⟨j, hj⟩ ⟨i, hi⟩
    have hne : i.val ≠ j.val := fun e => j.property (e ▸ i.property)
    exact Set.disjoint_left.mp (sep i.val j.val hne) hi hj

theorem markedPullbackPart_clopen (D : Set X) (C : I → Set X) (m : Set I)
    (closed : ∀ i, IsClosed (C i))
    (cover : ∀ x ∈ D, ∃ i, x ∈ C i)
    (sep : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    IsClopen (markedPullbackPart D C m) := by
  have hc (s : Set I) : IsClosed (markedPullbackPart D C s) :=
    isClosed_iUnion_of_finite fun i => (closed i.val).preimage continuous_subtype_val
  have ho : IsOpen (markedPullbackPart D C m) := by
    apply isClosed_compl_iff.mp
    rw [markedPullbackPart_compl D C m cover sep]
    exact hc _
  have hclosed := hc m
  constructor <;> assumption

end Q473Plus.Volume
