import CadOpenCover
open Set
namespace Q473Plus.Cad
theorem open_cover_coset_counts {S X G D : Type*} [TopologicalSpace S] [Nonempty S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Finite D]
    (pt : X → S) (image : X → Subgroup G) (degree : X → ℕ) (d : ℕ)
    (U : D → Set S) (op : ∀ i, IsOpen (U i)) (cov : ∀ s, ∃ i, s ∈ U i)
    (classes : ∀ i, ∃ R : Set (Subgroup G), R.Finite ∧ ∀ x, degree x ≤ d ∧ pt x ∈ U i → ∃ H ∈ R, ∃ a : G, image x = H.map (MulAut.conj a).toMonoidHom)
    (good : ∀ i, ∃ V : Set S, IsOpen V ∧ U i ⊆ closure (U i ∩ V) ∧
      ∀ x, degree x ≤ d → pt x ∈ U i ∩ V → IsOpen (image x : Set G)) :
    ∃ b : ℕ, (∀ x, degree x ≤ d → IsOpen (image x : Set G) →
      Finite (G ⧸ image x) ∧ Nat.card (G ⧸ image x) ≤ b) ∧
      ∀ (T : Finset X), (∀ x ∈ T, degree x ≤ d ∧ IsOpen (image x : Set G)) →
        (∑ x ∈ T, Nat.card (G ⧸ image x)) ≤ T.card * b := by
  obtain ⟨_, _, b, hb⟩ := bounded_images_open_cover pt image degree d U op cov classes good
  have count (x : X) (hd : degree x ≤ d) (ho : IsOpen (image x : Set G)) :
      Nat.card (G ⧸ image x) ≤ b := by
    exact hb x hd ho
  refine ⟨b, fun x hd ho => ⟨Subgroup.quotient_finite_of_isOpen _ ho, count x hd ho⟩, ?_⟩
  intro T hT
  calc
    (∑ x ∈ T, Nat.card (G ⧸ image x)) ≤ ∑ _x ∈ T, b :=
      Finset.sum_le_sum fun x hx => count x (hT x hx).1 (hT x hx).2
    _ = T.card * b := by simp

end Q473Plus.Cad
