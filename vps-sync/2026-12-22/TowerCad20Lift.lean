import Mathlib
namespace Q473Plus.Cad

theorem rational_lift_contradiction
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : Y → X)
    (hf : ∀ C : Set Y, IsClosed C → C ≠ Set.univ →
      IsClosed (f '' C) ∧ f '' C ≠ Set.univ)
    (s : Set Y) (hs : Dense (f '' s))
    (U : Set Y) (hU : IsOpen U)
    (g : U → Z) (hg : Continuous g) (hd : DenseRange g)
    (T : Set Z) (hT : IsClosed T) (hp : T ≠ Set.univ) :
    ¬ ∀ u : U, u.val ∈ s → g u ∈ T := by
  intro h
  have hsd : Dense s := by
    rw [dense_iff_closure_eq]
    by_contra hn
    obtain ⟨hc, hne⟩ := hf (closure s) isClosed_closure hn
    apply hne
    apply Set.eq_univ_of_forall
    intro x
    exact closure_minimal (Set.image_mono subset_closure) hc (hs x)
  apply hp
  apply Set.eq_univ_of_forall
  intro z
  refine closure_minimal ?_ hT (hd z)
  rintro _ ⟨u, rfl⟩
  by_contra hu
  have ho : IsOpen (Subtype.val '' (g ⁻¹' Tᶜ)) :=
    hU.isOpenMap_subtype_val _ (hT.isOpen_compl.preimage hg)
  obtain ⟨y, hy, hys⟩ := mem_closure_iff.mp (hsd u.val) _ ho ⟨u, hu, rfl⟩
  obtain ⟨v, hv, rfl⟩ := hy
  exact hv (h v hys)

end Q473Plus.Cad
