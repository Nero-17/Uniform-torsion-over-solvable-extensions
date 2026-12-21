import TreeFibre72
import Q473StrataInnerAvoid72

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry CategoryTheory MvPolynomial Strat22 Topology TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
variable {K B T : Type} [Field K]

def hitAtNative22 (G : GeometricFamily K) (D : Set ↥G.X) (u : G.B) : Prop :=
    let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {u}))
    NoetherianSpace F ∧ ∀ Z ∈ irreducibleComponents F,
      (size G).1.pred ≤ topologicalKrullDim ↥Z →
      ∃ z ∈ Z, z.val.val ∈ D

private theorem transportHitNative22 (G C : GeometricFamily K)
    (p : C.X ⟶ G.B) (j : C.X ⟶ G.X) (sq : j ≫ G.π = p)
    (D U : Set ↥G.X) (mem : ∀ y, j y ∈ U)
    (hits : ∀ x ∈ U, hitAtNative22 G D (G.π x)) :
    HitFibreNative17 G C p D := by
  intro y
  have eq : G.π (j y) = p y := congrArg (fun t : C.X ⟶ G.B => t y) sq
  exact (congrArg (hitAtNative22 G D) eq).mp (hits _ (mem y))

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
  exact transportHitNative22 (chartFamily E g) (chartFamily (b :: E) (q*g))
    (chartFamily (b :: E) (q*g)).π j sq D.carrier
    (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (chartIdeal E g) (rename some q))).carrier
    (fun y => (avoid y).2) hits

#print axioms chartInnerComponentRank72
end Q473Plus.Effect.FiniteProof.Strat23Support

