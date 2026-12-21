import Q473StrataRetainedHeightNative105
import Q473StrataRestrictionPrefixNative106
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem rootRetainedNative106 {K L : Type} [Field K] [Field L]
    (a : Ranked K) {T : Scheme} (u : T ⟶ a.family.B)
    (b : Spec (CommRingCat.of L) ⟶ T) {ι : Type} [Fintype ι]
    (V : ι → Set a.family.X) (disj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    {R : Type} [CommRing R] (A : ι → Type) [∀ j, CommRing (A j)]
    (embed : ∀ j, R →+* A j) (f : R →+* L) (p : ι → Polynomial R)
    (hp : ∀ j, (p j).Monic) (z : ∀ j, A j) (hz : ∀ j, (p j).eval₂ (embed j) (z j) = 0)
    (ds : ι → List ℕ) (n residual : ℕ) :
    let D := Spec (CommRingCat.of L)
    let π := a.family.π
    let S : TopologicalSpace.Closeds a.family.X := ⊤
    let i := (vanishingIdeal S).subschemeι
    let Y := {y : D ⟶ (vanishingIdeal S).subscheme //
      y ≫ i ≫ π = b ≫ u ∧ i (y (IsLocalRing.closedPoint L)) ∈ a.family.total}
    let Z := {z : D ⟶ pullback π u // z ≫ pullback.snd π u = b ∧
      (z ≫ pullback.fst π u) (IsLocalRing.closedPoint L) ∈ a.family.total}
    let eval := fun y : Y => i (y.val (IsLocalRing.closedPoint L))
    let C := {y : Y // eval y ∉ ⋃ j, V j}
    let O := fun j => {y : Y // eval y ∈ V j}
    ∀ x : ∀ j, O j → (A j →+* L), (∀ j a, (x j a).comp (embed j) = f) →
    (∀ j, ∀ g : AdjoinRoot (p j) →+* L, (∀ r, g (AdjoinRoot.of (p j) r) = f r) →
      recursiveRootNative100 n (ds j)
        {a : O j // (x j a).comp (AdjoinRoot.lift (embed j) (z j) (hz j)) = g}) →
    Finite C → Nat.card C ≤ residual →
    ∃ M H : ℕ, 1 ≤ M ∧ (∀ j, ∀ d ∈ (p j).natDegree :: ds j, d ≤ M) ∧
      Finite Z ∧ Nat.card Z ≤ (∑ _j : ι, M ^ H * n) + residual := by
  intro D π S i Y Z eval C O x compat cert hc hc'
  exact retainedHeightNative105 a u b V disj (fun j => (p j).natDegree :: ds j) n residual
    (fun j => restrictionPrefixNative106 (embed j) f (x j) (compat j)
      (p j) (hp j) (z j) (hz j) (ds j) n (cert j)) hc hc'
#print axioms rootRetainedNative106
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
