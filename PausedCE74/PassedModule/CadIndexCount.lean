import CadFrameOpen

namespace Q473Plus.Cad
variable {H X : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem open_index_count473 (M : X → Subgroup H) (degree : X → ℕ) (d : ℕ)
    (S : Set (Subgroup H)) (fin : S.Finite)
    (cover : ∀ x, degree x ≤ d → ∃ L ∈ S, ∃ a : H,
      M x = L.map (MulAut.conj a).toMonoidHom) :
    let indices := {n : ℕ | ∃ x, degree x ≤ d ∧ IsOpen (M x : Set H) ∧ (M x).index = n}
    indices.Finite ∧ indices.ncard ≤ {L ∈ S | IsOpen (L : Set H)}.ncard := by
  intro indices
  let representatives := {L ∈ S | IsOpen (L : Set H)}
  have hf : representatives.Finite := fin.subset (fun _ h => h.1)
  have incl : indices ⊆ (fun L : Subgroup H => L.index) '' representatives := by
    rintro n ⟨x,hx,ho,rfl⟩
    obtain ⟨L,hL,a,ha⟩ := cover x hx
    rw [ha] at ho ⊢
    exact ⟨L,⟨hL,(frame_open_iff473 L a).mp ho⟩,(frame_index473 L a).symm⟩
  have finiteImage := hf.image (fun L : Subgroup H => L.index)
  exact ⟨finiteImage.subset incl,
    (Set.ncard_le_ncard incl finiteImage).trans (Set.ncard_image_le (s := representatives) (f := fun L : Subgroup H => L.index) hf)⟩

end Q473Plus.Cad
