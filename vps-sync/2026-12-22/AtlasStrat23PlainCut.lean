import AtlasStrat23SameCut
import AtlasStrat23ConsGood
import CommonChartGood

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open MvPolynomial Payload Extend19 Leaf19 Atlas Atlas.Query Strat22
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {K B T : Type} [Field K] [Finite B] [Finite T]

theorem plainCut {p r : ℕ} (enc : ℕ → K) (surj : Function.Surjective enc)
    (b : B ≃ Fin p) (e : T ≃ Fin r) (E G : List (EquationCode (B ⊕ T)))
    (L : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    (hL : L = E.map (decodeEquation enc)) (hg : g = (G.map (decodeEquation enc)).prod)
    [dom : IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ Strat22.chartIdeal L g)]
    (par : Good (chartFamily L g))
    (dim : letI := supportDomain (chartBaseMap L g).toRingHom
           genericZero (RingHom.kerLift (chartBaseMap L g).toRingHom)) :
    ∃ q : EquationCode (B ⊕ T),
      Good (chartFamily (decodeEquation enc q :: L) g) ∧
      Prod.Lex (· < ·) (· < ·) (size (chartFamily (decodeEquation enc q :: L) g))
        (size (chartFamily L g)) ∧
      ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (a : Fin p → Ω),
        Finite {v : Fin r → Ω // holds id (tableQuery enc b e E (q :: G)) (Sum.elim v a)} := by
  refine sameCut enc surj b e E G L g hL hg par ?_ dim
  intro s _
  exact chartGood _ _ (closedConsFibre L (rename Sum.inl s) g par)

#print axioms plainCut
end Q473Plus.Effect.FiniteProof.Strat23Support
