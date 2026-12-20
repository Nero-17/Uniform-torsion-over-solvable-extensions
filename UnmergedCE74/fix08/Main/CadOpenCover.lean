import Q473Plus.Cad.BoundedDegree


open Set
namespace Q473Plus.Cad

/-- Each chart has a dense open good locus. No irreducibility is needed
for the total space. The closure is taken in the entire parameter space. -/
theorem bounded_images_open_cover {S X G D : Type*} [TopologicalSpace S] [Nonempty S]
    [Group G] [TopologicalSpace G] [Finite D]
    (pt : X → S) (image : X → Subgroup G) (degree : X → ℕ) (d : ℕ)
    (U : D → Set S) (op : ∀ i, IsOpen (U i)) (cov : ∀ s, ∃ i, s ∈ U i)
    (classes : ∀ i, ∃ R : Set (Subgroup G), R.Finite ∧ ∀ x, degree x ≤ d ∧ pt x ∈ U i → ∃ H ∈ R, ∃ a : G, image x = H.map (MulAut.conj a).toMonoidHom)
    (good : ∀ i, ∃ V : Set S, IsOpen V ∧ U i ⊆ closure (U i ∩ V) ∧
      ∀ x, degree x ≤ d → pt x ∈ U i ∩ V → IsOpen (image x : Set G)) :
    (∃ R : Set (Subgroup G), R.Finite ∧ ∀ x, degree x ≤ d → ∃ H ∈ R, ∃ a : G, image x = H.map (MulAut.conj a).toMonoidHom) ∧
    (∃ Z : Set S, IsClosed Z ∧ Z ≠ univ ∧ Dense Zᶜ ∧
      ∀ x, degree x ≤ d → ¬ IsOpen (image x : Set G) → pt x ∈ Z) ∧
    ∃ b : ℕ, ∀ x, degree x ≤ d → IsOpen (image x : Set G) → (image x).index ≤ b := by
  classical

  choose R hR using classes
  have fin : (⋃ i, R i).Finite := Set.finite_iUnion (fun i => (hR i).1)
  have rep : ∀ x, degree x ≤ d → ∃ H ∈ ⋃ i, R i, ∃ a : G,
      image x = H.map (MulAut.conj a).toMonoidHom := by
    intro x hx
    obtain ⟨i, hi⟩ := cov (pt x)
    obtain ⟨H,hH,ha⟩ := (hR i).2 x ⟨hx,hi⟩
    exact ⟨H, Set.mem_iUnion.mpr ⟨i,hH⟩, ha⟩
  refine ⟨⟨_,fin,rep⟩, ?_, conjugacy_index_bound image (fun x => degree x ≤ d) _ fin rep⟩
  choose V hV using good
  let W := ⋃ i, U i ∩ V i
  have ow : IsOpen W := isOpen_iUnion (fun i => (op i).inter (hV i).1)
  have dw : Dense W := by
    intro s
    obtain ⟨i, hi⟩ := cov s
    exact closure_mono (Set.subset_iUnion (fun j => U j ∩ V j) i) ((hV i).2.1 hi)
  let B := pt '' {x | degree x ≤ d ∧ ¬ IsOpen (image x : Set G)}
  have outside : closure B ⊆ Wᶜ := by
    apply closure_minimal _ ow.isClosed_compl
    rintro _ ⟨x, ⟨hd,hbad⟩, rfl⟩ hw
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hw
    exact hbad ((hV i).2.2 x hd hi)
  have dc : Dense (closure B)ᶜ := dw.mono (fun _ hw hb => outside hb hw)
  refine ⟨closure B, isClosed_closure, ?_, dc, fun x hd hn => subset_closure ⟨x,⟨hd,hn⟩,rfl⟩⟩
  intro h
  obtain ⟨s,hs⟩ := dc.nonempty
  apply hs
  rw [h]
  exact Set.mem_univ s

end Q473Plus.Cad

