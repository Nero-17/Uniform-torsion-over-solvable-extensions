import AtlasStrat23ClosedLex
import AtlasStrat23ConsDrop
import AtlasStrat23SupportFinite

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open MvPolynomial Payload Extend19 Leaf19 Atlas Atlas.Query
open Strat22
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {K B T : Type} [Field K] [Finite B] [Finite T]

theorem sameCut {p r : ℕ} (enc : ℕ → K) (surj : Function.Surjective enc)
    (b : B ≃ Fin p) (e : T ≃ Fin r) (E G : List (EquationCode (B ⊕ T)))
    (L : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    (hL : L = E.map (decodeEquation enc)) (hg : g = (G.map (decodeEquation enc)).prod)
    [dom : IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ Strat22.chartIdeal L g)]
    (par : Good (chartFamily L g))
    (children : ∀ s : MvPolynomial B K, chartBaseMap L g s ≠ 0 →
      Good (chartFamily (rename Sum.inl s :: L) g))
    (dim : letI := supportDomain (chartBaseMap L g).toRingHom
           genericZero (RingHom.kerLift (chartBaseMap L g).toRingHom)) :
    ∃ q : EquationCode (B ⊕ T),
      Good (chartFamily (decodeEquation enc q :: L) g) ∧
      Prod.Lex (· < ·) (· < ·) (size (chartFamily (decodeEquation enc q :: L) g))
        (size (chartFamily L g)) ∧
      ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (a : Fin p → Ω),
        Finite {v : Fin r → Ω // holds id (tableQuery enc b e E (q :: G)) (Sum.elim v a)} := by
  subst L
  subst g
  let L := E.map (decodeEquation enc)
  let g := (G.map (decodeEquation enc)).prod
  let _ := supportDomain (chartBaseMap L g).toRingHom
  let _ : IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal L g) := dom
  obtain ⟨s,nz,fin⟩ := support_chart_finite enc b e E G (chartBaseMap L g).toRingHom rfl dim
  obtain ⟨q,code⟩ := baseDenomCode T enc surj s
  have child := children s nz
  have drop := chart_support_cons_drop L g s nz par child
  refine ⟨q,?_,?_,fin q code⟩
  · rw [code]
    exact child
  · rw [code]
    exact closedConsLex L _ g child par drop

#print axioms sameCut
end Q473Plus.Effect.FiniteProof.Strat23Support
