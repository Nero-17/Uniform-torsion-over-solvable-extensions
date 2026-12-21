import Lift94
open Topology TopologicalSpace
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked AlgebraicGeometry MvPolynomial Strat22 CategoryTheory
open Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem testedPathInnerChildrenNative01 {K B T : Type} [Field K] [Encodable K] [DecidableEq K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (x : BranchPath) (n i : ℕ) (ok : atlasTest A (pathFamily root A x) n i = true)
    (ha : AtlasLocal (pathFamily root A x))
    (e : (pathFamily root A x).family = chartFamily E g)
    (dense : Dense (chartFamily E g).base) :
    let a := pathFamily root A x
    let U := inv (a.family.powers.q 0) ⁻¹' (atlasStage A a n i).V 0
    let V := Eq.mp (congrArg (fun F : GeometricFamily K => Set ↥F.B) e) U
    ∀ W : Set (PrimeSpectrum (MvPolynomial B K)), IsOpen W → W.Nonempty → W ⊆ V → ∃ η : (chartFamily E g).X, ∃ s : MvPolynomial B K,
      Ideal.Quotient.mk (chartIdeal E g)
        (rename (fun i : B => some (Sum.inl i)) s) ≠ 0 ∧
      (chartFamily E g).π η ∈ PrimeSpectrum.basicOpen s ∧
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial B K))) ⊆ W ∩ V ∧
      (∃ b : Smaller Ranked.rank a,
          b.val.family = chartFamily (rename Sum.inl s :: E) g ∧ AtlasLocal b.val) ∧
      ∀ b : MvPolynomial (B ⊕ T) K,
        let G := chartFamily E g
        let C := chartFamily (b :: E) (rename Sum.inl s * g)
        Good (chartFamily (rename Sum.inl s :: b :: E) g) ∧ Good C ∧ 0 < (Strat22.size G).1 ∧ (
          (∀ y : G.X, G.π y ∈ W →
            let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {G.π y}))
            NoetherianSpace F ∧ ∀ Z ∈ irreducibleComponents F,
              (Strat22.size G).1.pred ≤ topologicalKrullDim ↥Z →
              ∃ z ∈ Z, z.val.val ∈ PrimeSpectrum.basicOpen
                (Ideal.Quotient.mk (chartIdeal E g) (rename some b))) →
          ∃ child : Smaller Ranked.rank a, child.val.family = C ∧ AtlasLocal child.val ∧ child.val.rank = Strat22.size C) := by
  intro a U V W op ne inside
  obtain ⟨η,s,nz,mem,sub,closed,allInner⟩ :=
    testedPathShrunkRanks94 E g root A x n i ok ha e dense W op ne inside
  refine ⟨η,s,nz,mem,sub,closed,?_⟩
  intro b G C
  obtain ⟨outer,c,hr,drop⟩ := allInner b
  refine ⟨outer,c,hr,?_⟩
  intro hits
  obtain ⟨child,ec,hc,eq⟩ := Strat22.attained c
  obtain ⟨h₁,h₂⟩ := Strat22.least a e ha
  have liftRank : ∀ {u v w : ℕ × ℕ}, Prod.Lex (· < ·) (· < ·) u v →
      v.1 ≤ w.1 → v.2 ≤ w.2 → Prod.Lex (· < ·) (· < ·) u w := by
    rintro u v ⟨r,d⟩ h
    cases h with
    | left a b h =>
      intro le _
      exact Prod.Lex.left _ _ (lt_of_lt_of_le h le)
    | right a h =>
      intro le le'
      change a ≤ r at le
      rcases le.eq_or_lt with hEq | hLt
      · subst r
        exact Prod.Lex.right _ (lt_of_lt_of_le h le')
      · exact Prod.Lex.left _ _ hLt
  have smaller : Prod.Lex (· < ·) (· < ·) child.rank a.rank := by
    rw [eq]
    exact liftRank (drop hits) h₁ h₂
  exact ⟨⟨child,smaller⟩,ec,hc,eq⟩

#print axioms testedPathInnerChildrenNative01
end Q473Plus.Effect.FiniteProof.Strat23Support
