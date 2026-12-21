import CadOpenCover

open Set
namespace Q473Plus.Cad

/-- The same exceptional set and the same bound work at every cutoff up to d. -/
theorem simultaneous_exceptional_closure {S X G D : Type*}
    [TopologicalSpace S] [Nonempty S] [Group G] [TopologicalSpace G] [Finite D]
    (pt : X → S) (image : X → Subgroup G) (degree : X → ℕ) (d : ℕ)
    (U : D → Set S) (op : ∀ i, IsOpen (U i)) (cov : ∀ s, ∃ i, s ∈ U i)
    (classes : ∀ i, ∃ R : Set (Subgroup G), R.Finite ∧ ∀ x,
      degree x ≤ d ∧ pt x ∈ U i → ∃ H ∈ R, ∃ a : G,
        image x = H.map (MulAut.conj a).toMonoidHom)
    (good : ∀ i, ∃ V : Set S, IsOpen V ∧ U i ⊆ closure (U i ∩ V) ∧
      ∀ x, degree x ≤ d → pt x ∈ U i ∩ V → IsOpen (image x : Set G))
    (b : D → ℕ) (bound : ∀ i x, degree x ≤ d → pt x ∈ U i →
      IsOpen (image x : Set G) → (image x).index ≤ b i) :
    let Z := closure (pt '' {x | degree x ≤ d ∧ ¬ IsOpen (image x : Set G)})
    IsClosed Z ∧ Z ≠ univ ∧ Dense Zᶜ ∧
    ∃ i : D, (∀ j, b j ≤ b i) ∧
      ∀ e ≤ d, ∀ x, degree x ≤ e → pt x ∉ Z →
        IsOpen (image x : Set G) ∧ (image x).index ≤ b i := by
  classical
  obtain ⟨_, ⟨T,ct,nt,dt,inside⟩, _⟩ :=
    bounded_images_open_cover pt image degree d U op cov classes good
  let Z := closure (pt '' {x | degree x ≤ d ∧ ¬ IsOpen (image x : Set G)})
  have sub : Z ⊆ T := by
    apply closure_minimal _ ct
    rintro _ ⟨x, ⟨hx,hbad⟩,rfl⟩
    exact inside x hx hbad
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨j,_⟩ := cov s
  letI := Fintype.ofFinite D
  have hn : (Finset.univ : Finset D).Nonempty := ⟨j, Finset.mem_univ _⟩
  obtain ⟨i,_,maximal⟩ := Finset.exists_max_image Finset.univ b hn
  have largest : ∀ k, b k ≤ b i := fun k => maximal k (Finset.mem_univ _)
  refine ⟨isClosed_closure, ?_, dt.mono (Set.compl_subset_compl.mpr sub), i, largest, ?_⟩
  · intro h
    apply nt
    exact Set.eq_univ_of_forall fun y => sub (by rw [show Z = univ from h]; trivial)
  intro e he x hx hout
  have hd := hx.trans he
  have ho : IsOpen (image x : Set G) := by
    by_contra hn
    exact hout (subset_closure ⟨x,⟨hd,hn⟩,rfl⟩)
  obtain ⟨k,hk⟩ := cov (pt x)
  exact ⟨ho,(bound k x hd hk ho).trans (largest k)⟩

end Q473Plus.Cad
