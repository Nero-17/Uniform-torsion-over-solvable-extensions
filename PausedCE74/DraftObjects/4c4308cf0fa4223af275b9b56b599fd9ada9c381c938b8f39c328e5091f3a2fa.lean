import TreeActual72
namespace Q473Plus.Effect.FiniteProof
open Payload Payload.GeometricFamily
open CategoryTheory Topology TopologicalSpace Strat22 Strat23Support

set_option maxHeartbeats 500000

def finiteOpenLiveNative32 {K : Type} [Field K] (G C : GeometricFamily K)
    (p : C.X ⟶ G.B) : Prop :=
  ∀ y : C.X, ∃ u ∈ G.base,
    let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {u}))
    let H := ↥(Subtype.val ⁻¹' C.total : Set ↥(p ⁻¹' {p y}))
    NoetherianSpace F ∧ ∃ (k : ℕ) (V : Fin k → Set F), (∀ i, IsOpen (V i)) ∧
      (∀ Z ∈ irreducibleComponents F, (size G).1.pred ≤ topologicalKrullDim ↥Z →
        ∃ i, (Z ∩ V i).Nonempty) ∧
      ∃ g : H → F, IsInducing g ∧ ∀ z i, g z ∉ V i

theorem finiteOpenOfSingleNative32 {K : Type} [Field K] (G C : GeometricFamily K)
    (p : C.X ⟶ G.B) (live : OutFibreNative17 G C p) :
    finiteOpenLiveNative32 G C p := by
  intro y
  obtain ⟨u, hu, noeth, W, op, meet, emb, he⟩ := live y
  refine ⟨u, hu, noeth, 1, fun _ => W, fun _ => op, ?_, Subtype.val ∘ emb,
    IsInducing.subtypeVal.comp he, ?_⟩
  · intro Z hZ large
    exact ⟨0, meet Z hZ large⟩
  · intro v _
    exact (emb v).property

#print axioms finiteOpenOfSingleNative32

open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem decodedLiveNative32 {K B T : Type} [Field K]
    (es gs : List (MvPolynomial (B ⊕ T) K)) (b q : MvPolynomial (B ⊕ T) K)
    (hits : HitFibreNative17 (Strat23Support.chartFamily es gs.prod)
        (Strat23Support.chartFamily (b :: es) (q * gs.prod))
        (Strat23Support.chartFamily (b :: es) (q * gs.prod)).π
        (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Strat23Support.chartIdeal es gs.prod)
          (rename some b))).carrier) :
    finiteOpenLiveNative32 (Strat23Support.chartFamily es gs.prod)
      (Strat23Support.chartFamily (b :: es) (q :: gs).prod)
      (Strat23Support.chartFamily (b :: es) (q :: gs).prod).π := by
  obtain ⟨j, ind, sq, avoid⟩ := chartInnerAvoid72 es b q gs.prod
  let U := PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Strat23Support.chartIdeal es gs.prod)
    (rename some b))
  have live := innerFibreLive72 es b q gs.prod
    j ind sq U.carrier U.isOpen (fun y => (avoid y).1) hits
  let onProduct := fun t : MvPolynomial (B ⊕ T) K =>
    let child := Strat23Support.chartFamily (b :: es) t
    finiteOpenLiveNative32 (Strat23Support.chartFamily es gs.prod) child child.π
  have product : (q :: gs).prod = q * gs.prod := by rw [List.prod_cons]
  exact (congrArg onProduct product).mpr
    (finiteOpenOfSingleNative32 (Strat23Support.chartFamily es gs.prod)
      (Strat23Support.chartFamily (b :: es) (q * gs.prod))
      (Strat23Support.chartFamily (b :: es) (q * gs.prod)).π live)

#print axioms decodedLiveNative32
end Q473Plus.Effect.FiniteProof
