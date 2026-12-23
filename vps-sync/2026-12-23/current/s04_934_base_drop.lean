import Mathlib

open TopologicalSpace Order Topology

namespace Q473.BaseDrop934

theorem base_drop {S : Type*} [TopologicalSpace S] [IrreducibleSpace S]
    [NoetherianSpace S] {r : ℕ} (dim : topologicalKrullDim S = r)
    {B : Set S} (op : IsOpen B) (hne : B.Nonempty) :
    topologicalKrullDim ↥(Bᶜ : Set S) < topologicalKrullDim S ∧
    ∀ Z ∈ irreducibleComponents ↥(Bᶜ : Set S),
      topologicalKrullDim ↥Z < topologicalKrullDim S := by
  rw [dim]
  have drop : topologicalKrullDim ↥(Bᶜ : Set S) < r := by
    apply krullDim_lt_coe_iff.mpr
    intro l
    let g := IrreducibleCloseds.map (Subtype.val : ↥(Bᶜ : Set S) → S) continuous_subtype_val
    let q := l.map g (IrreducibleCloseds.map_strictMono_of_isInducing IsInducing.subtypeVal)
    let full : IrreducibleCloseds S := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ S, isClosed_univ⟩
    have h : q.last < full := by
      refine lt_of_le_not_ge (show (q.last : Set S) ⊆ Set.univ from Set.subset_univ _) ?_
      intro rev
      obtain ⟨x, hx⟩ := hne
      have mem := rev (show x ∈ full from Set.mem_univ x)
      change x ∈ closure (Subtype.val '' (l.last : Set ↥(Bᶜ : Set S))) at mem
      exact (closure_minimal (Set.image_subset_iff.mpr (fun z _ => z.property))
        op.isClosed_compl mem) hx
    exact Nat.cast_le.mp ((LTSeries.length_le_krullDim (q.snoc full h)).trans dim.le)
  refine ⟨drop, ?_⟩
  intro Z _
  apply krullDim_lt_coe_iff.mpr
  intro l
  let g := IrreducibleCloseds.map (Subtype.val : ↥Z → ↥(Bᶜ : Set S)) continuous_subtype_val
  let q := l.map g (IrreducibleCloseds.map_strictMono_of_isInducing IsInducing.subtypeVal)
  exact krullDim_lt_coe_iff.mp drop q

end Q473.BaseDrop934
