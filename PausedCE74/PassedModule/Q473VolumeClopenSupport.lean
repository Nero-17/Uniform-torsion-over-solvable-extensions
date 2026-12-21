import Mathlib
open Module Filter
namespace Q473Plus.Cad
theorem local_single_branch_disjoint {X : Type*} [TopologicalSpace X]
    (A B : Set X) (hne : A ≠ B)
    (localBranch : ∀ x ∈ A ∩ B, ∃ U C : Set X, IsClosed C ∧
      A ⊆ closure (A ∩ U) ∧ B ⊆ closure (B ∩ U) ∧
      (A ∪ B) ∩ U ⊆ C ∧ (A ⊆ C → A = C) ∧ (B ⊆ C → B = C)) :
    Disjoint A B := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨U,C,hC,ha,hb,sub,ma,mb⟩ := localBranch x ⟨hx,hy⟩
  have ac : A ⊆ C := ha.trans (closure_minimal (by
    intro y h
    exact sub ⟨Or.inl h.1,h.2⟩) hC)
  have bc : B ⊆ C := hb.trans (closure_minimal (by
    intro y h
    exact sub ⟨Or.inr h.1,h.2⟩) hC)
  exact hne ((ma ac).trans (mb bc).symm)

theorem volumeMarkedClopen {X I : Type*} [TopologicalSpace X] [Finite I]
    (C : I → Set X) (hc : ∀ i, IsClosed (C i))
    (cover : ∀ x, ∃ i, x ∈ C i)
    (unique : ∀ x i j, x ∈ C i → x ∈ C j → i = j) (S : Set I) :
    IsClopen (⋃ i : S, C i.val) := by
  classical
  have eqc : (⋃ i : S, C i.val)ᶜ = ⋃ i : ↥(Sᶜ), C i.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := cover x
      exact Set.mem_iUnion.mpr ⟨⟨i, fun h => hx (Set.mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)⟩,hi⟩
    · intro hx hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
      apply i.property
      change i.val ∈ S
      rw [unique x i.val j.val hi hj]
      exact j.property
  have hclosed : IsClosed (⋃ i : S, C i.val) := isClosed_iUnion_of_finite (fun i : S => hc i.val)
  have hcompl : IsClosed (⋃ i : S, C i.val)ᶜ := by
    rw [eqc]
    exact isClosed_iUnion_of_finite (fun i : ↥(Sᶜ) => hc i.val)
  have hopen : IsOpen (⋃ i : S, C i.val) := by simpa using hcompl.isOpen_compl
  constructor <;> assumption
end Q473Plus.Cad
