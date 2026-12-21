import TreeFibre72
import Q473StrataInnerAvoid72

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry CategoryTheory MvPolynomial Strat22 Topology TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
variable {K B T : Type} [Field K]

theorem chartInnerComponentRank72 (E : List (MvPolynomial (B ⊕ T) K))
    (b q g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g)) (hr : 0 < (size (chartFamily E g)).1)
    (hits : let G := chartFamily E g
            ∀ x : G.X, x ∈ PrimeSpectrum.basicOpen
              (Ideal.Quotient.mk (chartIdeal E g) (rename some q)) →
              let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {G.π x}))
              NoetherianSpace F ∧ ∀ Z ∈ irreducibleComponents F,
                (size G).1.pred ≤ topologicalKrullDim ↥Z →
                ∃ z ∈ Z, z.val.val ∈ PrimeSpectrum.basicOpen
                  (Ideal.Quotient.mk (chartIdeal E g) (rename some b))) :
    Prod.Lex (· < ·) (· < ·) (size (chartFamily (b :: E) (q*g))) (size (chartFamily E g)) := by
  obtain ⟨j,ind,sq,avoid⟩ := chartInnerAvoid72 E b q g
  apply actualComponentTree68 p (chartActualInnerGood24 E b q g p) hr
  let D := PrimeSpectrum.basicOpen (Ideal.Quotient.mk (chartIdeal E g) (rename some b))
  apply innerFibreLive72 E b q g j ind sq D.carrier D.isOpen (fun y => (avoid y).1)
  let G := chartFamily E g
  let C := chartFamily (b :: E) (q*g)
  intro y
  have hy := hits (j y) (avoid y).2
  have eq : G.π (j y) = C.π y := congrArg (fun t : C.X ⟶ G.B => t y) sq
  let P : G.B → Prop := fun u =>
    let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {u}))
    NoetherianSpace F ∧ ∀ Z ∈ irreducibleComponents F,
      (size G).1.pred ≤ topologicalKrullDim ↥Z →
      ∃ z ∈ Z, z.val.val ∈ D.carrier
  apply (congrArg P eq).mp
  exact hy

#print axioms chartInnerComponentRank72
end Q473Plus.Effect.FiniteProof.Strat23Support

