import Mathlib

namespace Q473.S11_2650

open Set

theorem betti_support {I G : Type*} [Finite I] [TopologicalSpace G]
    (act : G → Equiv.Perm I) (loc : ∀ i j, IsOpen {g | act g i = j})
    (betti : Set G) (hd : Dense betti) (inside : I → Prop) :
    {g | ∀ i, inside (act g i) ↔ inside i} ⊆
      closure (betti ∩ {g | ∀ i, inside (act g i) ↔ inside i}) := by
  intro g hg
  apply mem_closure_iff.mpr
  intro U hU hgU
  let V : Set G := ⋂ i, {b | act b i = act g i}
  have hV : IsOpen V := isOpen_iInter_of_finite fun i => loc i (act g i)
  have hgV : g ∈ V := mem_iInter.mpr fun _ => rfl
  obtain ⟨b, ⟨hbU, hbV⟩, hb⟩ :=
    mem_closure_iff.mp (hd g) (U ∩ V) (hU.inter hV) ⟨hgU, hgV⟩
  refine ⟨b, hbU, hb, ?_⟩
  intro i
  have hi : act b i = act g i := mem_iInter.mp hbV i
  rw [hi]
  exact hg i

end Q473.S11_2650
