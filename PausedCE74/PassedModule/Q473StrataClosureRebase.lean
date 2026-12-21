import Q473StrataProjectionDrop
import Q473StrataTreeP

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial Strat22 CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem chartProjectionClosedRebase24 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    (V : Set (PrimeSpectrum (MvPolynomial B K))) (op : IsOpen V)
    (η : (chartFamily E g).X) (hb : (chartFamily E g).π η ∈ V)
    (p : Good (chartFamily E g)) :
    ∃ s : MvPolynomial B K,
      (chartFamily E g).π η ∈ PrimeSpectrum.basicOpen s ∧
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial B K))) ⊆ V ∧
      (Good (chartFamily (rename Sum.inl s :: E) g) →
        (Strat22.size (chartFamily (rename Sum.inl s :: E) g)).2 <
          (Strat22.size (chartFamily E g)).2) ∧
      (let j := Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span ({s} : Set (MvPolynomial B K)))))
       ∀ (W : Scheme.{0}) (a : W ⟶ (chartFamily E g).X) (b : W ⟶ Spec (CommRingCat.of (MvPolynomial B K ⧸ Ideal.span ({s} : Set (MvPolynomial B K)))))
         (_ : b ≫ j = a ≫ (chartFamily E g).π),
         ∃! u : W ⟶ ((chartFamily E g).rebase j).X,
           u ≫ ((chartFamily E g).rebase j).π = b ∧
           u ≫ pullback.snd j (chartFamily E g).π = a) := by
  obtain ⟨s,_,hm,hs,hd⟩ := chartProjectionPrincipalDrop21 E g V op η hb p
  refine ⟨s,hm,hs,hd,?_⟩
  intro j W a b h
  refine ⟨pullback.lift b a h, ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩, ?_⟩
  intro u hu
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    exact hu.1
  · rw [pullback.lift_snd]
    exact hu.2

end Q473Plus.Effect.FiniteProof.Strat23Support
