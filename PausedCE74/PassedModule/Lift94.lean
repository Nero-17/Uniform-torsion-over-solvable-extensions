import Lift92
open Topology TopologicalSpace
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked AlgebraicGeometry MvPolynomial Strat22 CategoryTheory
open Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem testedPathShrunkRanks94 {K B T : Type} [Field K] [Encodable K] [DecidableEq K]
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
          Prod.Lex (· < ·) (· < ·) (Strat22.size C) (Strat22.size G)) := by
  intro a U V
  intro W op ne inside
  have p : Good (chartFamily E g) := ⟨a,e,ha⟩
  obtain ⟨y,hy⟩ := ne
  obtain ⟨u,hu,hs⟩ := mem_closure_iff.mp (dense y) W op hy
  obtain ⟨η,s,nz,mem,sub,drop⟩ := chartPrincipalDropOfSupport21 E g W op u hu hs p
  refine ⟨η,s,nz,mem,fun _ h => ⟨sub h, inside (sub h)⟩,?_,?_⟩
  · have c := chartPrefixGood24 E (rename Sum.inl s) g p
    obtain ⟨b,eb,t,eq⟩ := Strat22.attained c
    obtain ⟨i,j⟩ := Strat22.least a e ha
    have smallerRank : Prod.Lex (· < ·) (· < ·) b.rank a.rank := by
      rw [eq]
      exact rankDrops (le_trans (selectedPrefixImmersion21 E g s p c).1 i)
        (lt_of_lt_of_le (drop c) j)
    exact ⟨⟨b,smallerRank⟩,eb,t⟩
  have hr : 0 < (Strat22.size (chartFamily E g)).1 := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hb : (chartFamily E g).π η ∈ (chartFamily E g).base :=
      subset_closure (show (chartFamily E g).π η ∈ Set.range (chartFamily E g).π from ⟨η,rfl⟩)
    have empty := (Strat22.leastZeroIffEmpty72 p).mp hz _ hb
    exact empty.false ⟨⟨η,rfl⟩, Set.mem_univ _⟩
  intro b G C
  have closed := chartPrefixGood24 (b :: E) (rename Sum.inl s) g (chartPrefixGood24 E b g p)
  refine ⟨closed, chartActualInnerGood24 E b (rename Sum.inl s) g p,hr,?_⟩
  intro hits
  apply chartInnerComponentRank72 E b (rename Sum.inl s) g p hr
  intro parentFamily y hy
  apply hits y
  apply sub
  change Ideal.Quotient.mk (chartIdeal E g)
    (rename (fun i : B => some (Sum.inl i)) s) ∉ y.asIdeal
  change Ideal.Quotient.mk (chartIdeal E g)
    (rename some (rename Sum.inl s)) ∉ y.asIdeal at hy
  simpa only [MvPolynomial.rename_rename, Function.comp_def] using hy

#print axioms testedPathShrunkRanks94
end Q473Plus.Effect.FiniteProof.Strat23Support

