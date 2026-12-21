import Q473StrataClosedPrefixGood
import AtlasStrat23FibreLE
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked CategoryTheory AlgebraicGeometry MvPolynomial Strat22 Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

theorem chartOpenFibre78 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (u g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g))
    (j : (chartFamily E u).X ⟶ (chartFamily E g).X) [IsOpenImmersion j]
    (sq : j ≫ (chartFamily E g).π = (chartFamily E u).π) :
    (chartFamily E u).FibreAt ℂ := by
  obtain ⟨a,e,h⟩ := p
  have parent := h.good
  rw [e] at parent
  have comm : j ≫ (chartFamily E g).π = (chartFamily E u).π ≫ 𝟙 (chartFamily E g).B :=
    sq.trans (Category.comp_id (chartFamily E u).π).symm
  exact parent.immersion (G := chartFamily E u) j
    (inferInstanceAs (IsImmersion j)) (𝟙 (chartFamily E g).B) comm


end Q473Plus.Effect.FiniteProof.Strat23Support
