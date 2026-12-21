import Mathlib
open MeasureTheory
namespace Q473Plus.Cad

theorem fixed_chart116 {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (S : Set X) (hc : IsCompact S) (O : S → Set X)
    (op : ∀ x, IsOpen (O x)) (mem : ∀ x, x.val ∈ O x)
    (dich : ∀ x, O x ⊆ S ∨ μ (S ∩ O x) = 0) (pos : μ S ≠ 0) : ∃ x, O x ⊆ S := by
  classical
  by_contra hn
  have cover : S ⊆ ⋃ x, O x := fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,mem ⟨y,hy⟩⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover O op cover
  have hnull : μ (⋃ i : ↥s, S ∩ O i.val) = 0 :=
    measure_iUnion_null (fun i => (dich i.val).resolve_left (fun h => hn ⟨i.val,h⟩))
  apply pos
  refine measure_mono_null ?_ hnull
  intro y hy
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hs hy)
  obtain ⟨hi,ho⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨⟨x,hi⟩,hy,ho⟩

theorem fixed_equations116 {X I R : Type*} [MeasurableSpace X] [Zero R]
    (μ : Measure X) (S O : Set X) (f : I → X → R)
    (eqn : ∀ x ∈ O, x ∈ S ↔ ∀ i, f i x = 0)
    (null : ∀ i, (∃ y ∈ O, f i y ≠ 0) → μ {y | y ∈ O ∧ f i y = 0} = 0) :
    O ⊆ S ∨ μ (S ∩ O) = 0 := by
  by_cases h : O ⊆ S
  · exact Or.inl h
  right
  obtain ⟨y,hy,hn⟩ := Set.not_subset.mp h
  obtain ⟨i,hi⟩ := not_forall.mp (mt (eqn y hy).mpr hn)
  refine measure_mono_null ?_ (null i ⟨y,hy,hi⟩)
  intro x hx
  exact ⟨hx.2,(eqn x hx.2).mp hx.1 i⟩

#print axioms fixed_chart116
#print axioms fixed_equations116
end Q473Plus.Cad
