import ChartOpenBound85
import Q473StrataActualInner
import Q473StrataInterfacesSingle
import Q473StrataTreeRank
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked CategoryTheory AlgebraicGeometry MvPolynomial Strat22 Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

theorem chartOpenRank76 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (u g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g))
    (j : (chartFamily E u).X ⟶ (chartFamily E g).X) [IsOpenImmersion j]
    (sq : j ≫ (chartFamily E g).π = (chartFamily E u).π) :
    (size (chartFamily E u)).1 ≤ (size (chartFamily E g)).1 ∧
    (size (chartFamily E u)).2 ≤ (size (chartFamily E g)).2 := by
  obtain ⟨w,e,h,eq⟩ := Strat22.attained p
  have bounds := chartOpenBound85 E u g p j sq w e h
  rw [← eq]
  exact bounds

theorem chartExteriorRank76 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g b : MvPolynomial (B ⊕ T) K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    (s : MvPolynomial B K)
    (nz : Ideal.Quotient.mk (chartIdeal E g)
      (rename (fun i : B => some (Sum.inl i)) s) ≠ 0)
    (p : Good (chartFamily E g)) :
    Prod.Lex (· < ·) (· < ·) (size (chartFamily (rename Sum.inl s :: E) (b*g)))
      (size (chartFamily E g)) := by
  let L := rename (Sum.inl : B → B ⊕ T) s :: E
  have c := chartPrefixGood24 E (rename Sum.inl s) g p
  letI := chartOpenImmersion24 L b g
  obtain ⟨r,d⟩ := chartOpenRank76 L (b*g) g c _ (chartOpenMapSquare24 L b g)
  exact rankDrops (le_trans r (selectedPrefixImmersion21 E g s p c).1)
    (lt_of_le_of_lt d (chart_selected_single_prefix_drop21 E g s nz p c))

#print axioms chartExteriorRank76
end Q473Plus.Effect.FiniteProof.Strat23Support
