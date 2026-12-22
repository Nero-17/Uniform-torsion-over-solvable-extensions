import AtlasStrat23Square
import AtlasStrat23BaseDrop

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload CategoryTheory AlgebraicGeometry MvPolynomial Topology Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K B T : Type} [Field K]

theorem chart_closed_base_drop (E H : List (MvPolynomial (B ⊕ T) K))
    (g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g)) (c : Good (chartFamily (E ++ H) g))
    [IrreducibleSpace ↥(closure (chartFamily E g).base)]
    (U : Set ↥(closure (chartFamily E g).base)) (op : IsOpen U) (ne : U.Nonempty)
    (avoid : ∀ x : (chartFamily (E ++ H) g).X,
      ∀ hx : (chartFamily (E ++ H) g).π x ∈ closure (chartFamily E g).base,
        (⟨(chartFamily (E ++ H) g).π x,hx⟩ : ↥(closure (chartFamily E g).base)) ∉ U) :
    (Strat22.size (chartFamily (E ++ H) g)).2 < (Strat22.size (chartFamily E g)).2 := by
  obtain ⟨_,_,sub⟩ := chart_closed_cut E H g
  let f := Set.inclusion (closure_mono sub)
  have emb : IsInducing f := by
    apply IsInducing.subtypeVal.of_comp_iff.mp
    exact IsInducing.subtypeVal
  apply base_drop p c f emb U op ne
  obtain ⟨V,v,rfl⟩ := isOpen_induced_iff.mp op
  have inside : Set.range (chartFamily (E ++ H) g).π ⊆ Vᶜ := by
    rintro _ ⟨x,rfl⟩
    exact avoid x (subset_closure (sub (subset_closure ⟨x,rfl⟩)))
  have small : (chartFamily (E ++ H) g).base ⊆ Vᶜ :=
    closure_minimal inside v.isClosed_compl
  intro y
  exact closure_minimal small v.isClosed_compl y.property

#print axioms chart_closed_base_drop
end Q473Plus.Effect.FiniteProof.Strat23Support
