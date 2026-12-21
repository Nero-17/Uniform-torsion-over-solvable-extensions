import CadOpenCover
open Set
namespace Q473Plus.Cad
theorem open_cover_all_degree_counts {S X G D : Type*} [TopologicalSpace S] [Nonempty S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Finite D]
    (pt : X → S) (image : X → Subgroup G) (degree : X → ℕ) (d : ℕ)
    (U : D → Set S) (op : ∀ i, IsOpen (U i)) (cov : ∀ s, ∃ i, s ∈ U i)
    (classes : ∀ i, ∃ R : Set (Subgroup G), R.Finite ∧ ∀ x, degree x ≤ d ∧ pt x ∈ U i → ∃ H ∈ R, ∃ a : G, image x = H.map (MulAut.conj a).toMonoidHom)
    (good : ∀ i, ∃ V : Set S, IsOpen V ∧ U i ⊆ closure (U i ∩ V) ∧
      ∀ x, degree x ≤ d → pt x ∈ U i ∩ V → IsOpen (image x : Set G)) :
    let Z := closure (pt '' {x | degree x ≤ d ∧ ¬ IsOpen (image x : Set G)})
    IsClosed Z ∧ Z ≠ univ ∧ Dense Zᶜ ∧
      ∃ b : ℕ, ∀ e ≤ d,
        closure (pt '' {x | degree x ≤ e ∧ ¬ IsOpen (image x : Set G)}) ⊆ Z ∧
        ∀ x, degree x ≤ e → pt x ∉ Z →
          IsOpen (image x : Set G) ∧ Finite (G ⧸ image x) ∧ Nat.card (G ⧸ image x) ≤ b := by
  obtain ⟨_, ⟨T,ct,nt,dt,inside⟩, b, hb⟩ :=
    bounded_images_open_cover pt image degree d U op cov classes good
  let Z := closure (pt '' {x | degree x ≤ d ∧ ¬ IsOpen (image x : Set G)})
  have sub : Z ⊆ T := by
    apply closure_minimal _ ct
    rintro _ ⟨x, ⟨hd, hn⟩, rfl⟩
    exact inside x hd hn
  have proper : Z ≠ univ := by
    intro h
    apply nt
    exact Set.Subset.antisymm (Set.subset_univ _) (h ▸ sub)
  refine ⟨isClosed_closure, proper, dt.mono (Set.compl_subset_compl.mpr sub), b, ?_⟩
  intro e he
  constructor
  · apply closure_mono
    rintro _ ⟨x, ⟨hx,hn⟩, rfl⟩
    exact ⟨x,⟨hx.trans he,hn⟩,rfl⟩
  intro x hx hout
  have ho : IsOpen (image x : Set G) := by
    by_contra hn
    exact hout (subset_closure ⟨x,⟨hx.trans he,hn⟩,rfl⟩)
  exact ⟨ho, Subgroup.quotient_finite_of_isOpen _ ho, hb x (hx.trans he) ho⟩

end Q473Plus.Cad
