import Mathlib

open AlgebraicGeometry

namespace Cartier473

theorem real_dense_avoids {X : Scheme.{0}}
    (fin : (irreducibleComponents X).Finite)
    (H : X.IdealSheafData) (hd : Dense ((H.support : Set X)ᶜ)) :
    ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X) := by
  intro C hc sub
  have aux : ∀ S : Set (Set X), S.Finite → S ⊆ irreducibleComponents X \ {C} →
      (C ∩ (⋃₀ S)ᶜ).Nonempty := by
    intro S hf
    induction S, hf using Set.Finite.induction_on with
    | empty =>
      intro _
      simpa using hc.1.nonempty
    | @insert W S _ hf ih =>
      intro h
      have hw := h (Set.mem_insert W S)
      have hs : S ⊆ irreducibleComponents X \ {C} :=
        fun _ hx => h (Set.mem_insert_of_mem _ hx)
      have closedS : IsClosed (⋃₀ S) := by
        rw [Set.sUnion_eq_biUnion]
        exact hf.isClosed_biUnion fun Z hz => isClosed_of_mem_irreducibleComponents Z (hs hz).1
      have hW : (C ∩ Wᶜ).Nonempty := by
        by_contra hn
        have hsub : C ⊆ W := fun x hx => by
          by_contra hnot
          exact hn ⟨x, hx, hnot⟩
        exact hw.2 (show W = C from Set.Subset.antisymm (hc.2 hw.1.1 hsub) hsub)
      obtain ⟨x, hx, hxW, hxS⟩ := hc.1.isPreirreducible Wᶜ (⋃₀ S)ᶜ
        (isClosed_of_mem_irreducibleComponents W hw.1).isOpen_compl
        closedS.isOpen_compl hW (ih hs)
      rw [Set.sUnion_insert, Set.compl_union]
      exact ⟨x, hx, hxW, hxS⟩
  let D := irreducibleComponents X \ {C}
  obtain ⟨x, _, hx'⟩ := aux D fin.sdiff (Set.Subset.refl _)
  have closed : IsClosed (⋃₀ D) := by
    rw [Set.sUnion_eq_biUnion]
    exact fin.sdiff.isClosed_biUnion fun W hw =>
      isClosed_of_mem_irreducibleComponents W hw.1
  obtain ⟨y, hy, hn⟩ := hd.inter_open_nonempty _ closed.isOpen_compl ⟨x, hx'⟩
  apply hn
  apply sub
  by_contra h
  apply hy
  refine ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩,
    mem_irreducibleComponent⟩
  intro he
  change irreducibleComponent y = C at he
  exact h (he ▸ (show y ∈ irreducibleComponent y from mem_irreducibleComponent))

end Cartier473


