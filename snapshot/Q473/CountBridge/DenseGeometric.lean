import Q473.CountBridge.Problems
import Q473.CountBridge.BaseChange

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.CountBridge

universe u

/-- After extending the field, the projection is open and has a single
    point above each rational point of the original scheme. -/
theorem geometric_of_dense {k : Type u} [Field k] {B : Scheme.{u}} [IrreducibleSpace B]
    (β : B ⟶ ptSpec k) (h : Dense (sectionPoints β)) : GeometricallyIrreducible β := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ g
  have : PreirreducibleSpace ↥(pullback β g : Scheme.{u}) := by
    apply PreirreducibleSpace.of_forall_nonempty_inter
    intro U V hU hV hu hv
    have ou := (pullback.fst β g).isOpenMap U hU
    have ov := (pullback.fst β g).isOpenMap V hV
    have meet := nonempty_preirreducible_inter ou ov
      (hu.image (pullback.fst β g)) (hv.image (pullback.fst β g))
    obtain ⟨b, ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩, s, hs, hb⟩ :=
      dense_iff_inter_open.mp h _ (ou.inter ov) meet
    have xs : x ∈ pullback.fst β g ⁻¹' Set.range s := by
      rw [Set.mem_preimage, ex]
      exact hb
    have ys : y ∈ pullback.fst β g ⁻¹' Set.range s := by
      rw [Set.mem_preimage, ey]
      exact hb
    obtain ⟨t, ht⟩ := preimage_section_range β g s hs xs
    obtain ⟨u, hu'⟩ := preimage_section_range β g s hs ys
    have eq : x = y := by
      rw [← ht, ← hu', Subsingleton.elim t u]
    exact ⟨x, hx, eq.symm ▸ hy⟩
  obtain ⟨_, _, s, hs, _⟩ :=
    dense_iff_inter_open.mp h Set.univ isOpen_univ Set.univ_nonempty
  let t : ptSpec K ⟶ pullback β g := pullback.lift (g ≫ s) (𝟙 _)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  exact ⟨⟨t (Classical.arbitrary (ptSpec K))⟩⟩

end Q473.CountBridge
