import CadAllDegreeCounts
import CadCosetCounts
open Set
namespace Q473Plus.Cad
theorem open_cover_degree_weighted_counts {S X G D : Type*} [TopologicalSpace S] [Nonempty S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Finite D]
    (pt : X → S) (image : X → Subgroup G) (degree : X → ℕ) (d : ℕ)
    (U : D → Set S) (op : ∀ i, IsOpen (U i)) (cov : ∀ s, ∃ i, s ∈ U i)
    (classes : ∀ i, ∃ R : Set (Subgroup G), R.Finite ∧ ∀ x, degree x ≤ d ∧ pt x ∈ U i → ∃ H ∈ R, ∃ a : G, image x = H.map (MulAut.conj a).toMonoidHom)
    (good : ∀ i, ∃ V : Set S, IsOpen V ∧ U i ⊆ closure (U i ∩ V) ∧
      ∀ x, degree x ≤ d → pt x ∈ U i ∩ V → IsOpen (image x : Set G)) :
    let Z := closure (pt '' {x | degree x ≤ d ∧ ¬ IsOpen (image x : Set G)})
    IsClosed Z ∧ Z ≠ univ ∧ Dense Zᶜ ∧
      ∃ b : ℕ, ∀ e ≤ d, ∀ T : Finset X,
        (∀ x ∈ T, degree x ≤ e ∧ pt x ∉ Z) →
        (∀ x ∈ T, Finite (G ⧸ image x)) ∧
        (∑ x ∈ T, Nat.card (G ⧸ image x)) ≤ T.card * b ∧
        (∑ x ∈ T, degree x * Nat.card (G ⧸ image x)) ≤ (∑ x ∈ T, degree x) * b ∧
        (∑ x ∈ T, degree x) * b ≤ T.card * e * b := by
  obtain ⟨closed, proper, dense, a, ha⟩ :=
    open_cover_all_degree_counts pt image degree d U op cov classes good
  obtain ⟨b, count, total⟩ :=
    open_cover_coset_counts pt image degree d U op cov classes good
  refine ⟨closed, proper, dense, b, ?_⟩
  intro e he T hT
  have eligible (x) (hx : x ∈ T) : degree x ≤ d ∧ IsOpen (image x : Set G) :=
    ⟨(hT x hx).1.trans he, ((ha e he).2 x (hT x hx).1 (hT x hx).2).1⟩
  refine ⟨fun x hx => (count x (eligible x hx).1 (eligible x hx).2).1,
    total T eligible, ?_, ?_⟩
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x hx =>
      Nat.mul_le_mul_left _ (count x (eligible x hx).1 (eligible x hx).2).2
  · apply Nat.mul_le_mul_right
    calc
      (∑ x ∈ T, degree x) ≤ ∑ _x ∈ T, e := Finset.sum_le_sum fun x hx => (hT x hx).1
      _ = T.card * e := by simp

end Q473Plus.Cad
