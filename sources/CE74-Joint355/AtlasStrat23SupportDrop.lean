import AtlasStrat23ClosedBase
import AtlasStrat23Avoid

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial Topology Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {K B T : Type} [Field K]

theorem chart_support_drop (E H : List (MvPolynomial (B ⊕ T) K))
    (g : MvPolynomial (B ⊕ T) K) (s : MvPolynomial B K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    (nz : Ideal.Quotient.mk (chartIdeal E g)
      (rename (fun b : B => some (Sum.inl b)) s) ≠ 0)
    (hs : rename Sum.inl s ∈ H)
    (p : Good (chartFamily E g)) (c : Good (chartFamily (E ++ H) g)) :
    (Strat22.size (chartFamily (E ++ H) g)).2 < (Strat22.size (chartFamily E g)).2 := by
  let R := MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g
  letI : IrreducibleSpace (chartFamily E g).X :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum R))
  have entire : IsIrreducible (Set.univ : Set ↥(chartFamily E g).X) :=
    ⟨Set.univ_nonempty,PreirreducibleSpace.isPreirreducible_univ⟩
  have ir : IsIrreducible (Set.range (chartFamily E g).π) := by
    simpa only [Set.image_univ] using
      entire.image (chartFamily E g).π (chartFamily E g).π.continuous.continuousOn
  letI : IrreducibleSpace ↥(closure (chartFamily E g).base) :=
    isIrreducible_iff_irreducibleSpace.mp ir.closure.closure
  let x : PrimeSpectrum R := ⟨⊥,inferInstance⟩
  have hit : (chartFamily E g).π x ∈ PrimeSpectrum.basicOpen s := by
    change Ideal.Quotient.mk (chartIdeal E g)
      (rename (fun b : B => some (Sum.inl b)) s) ∉ (⊥ : Ideal R)
    exact fun h => nz (Ideal.mem_bot.mp h)
  let U : Set ↥(closure (chartFamily E g).base) :=
    Subtype.val ⁻¹' (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial B K)))
  apply chart_closed_base_drop E H g p c U
  · exact (PrimeSpectrum.basicOpen s).isOpen.preimage continuous_subtype_val
  · exact ⟨⟨(chartFamily E g).π x,subset_closure (subset_closure ⟨x,rfl⟩)⟩,hit⟩
  · intro y _
    exact chart_avoid_basic (E ++ H) g s (List.mem_append.mpr (Or.inr hs)) y

#print axioms chart_support_drop
end Q473Plus.Effect.FiniteProof.Strat23Support
