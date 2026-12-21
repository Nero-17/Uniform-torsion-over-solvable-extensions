import ComponentChevalley72

theorem denseOpenAtGeneric89 {X : Type*} [TopologicalSpace X] {C U W : Set X} {x : X}
    (gen : closure ({x} : Set X) = C) (op : IsOpen U) (den : Dense U)
    (wo : IsOpen W) (hw : x ∈ W) (sub : W ⊆ C) : x ∈ U := by
  obtain ⟨y, hy, hu⟩ := mem_closure_iff.mp (den x) W wo hw
  have h := sub hy
  rw [← gen] at h
  obtain ⟨z, hz, he⟩ := mem_closure_iff.mp h U op hu
  have e : z = x := he
  exact e ▸ hz

#print axioms denseOpenAtGeneric89
