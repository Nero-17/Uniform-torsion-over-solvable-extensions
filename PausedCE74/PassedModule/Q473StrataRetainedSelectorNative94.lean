import Q473StrataRationalSelectorNative94
import Q473StrataRetainedBaseChangeBoundNative93
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem retainedSelectorNative94 {K L : Type} [Field K] [Field L]
    (a : Ranked K) {T : Scheme} (u : T ⟶ a.family.B)
    (b : Spec (CommRingCat.of L) ⟶ T) {ι : Type} [Fintype ι]
    (V : ι → Set a.family.X) (disj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (p : ι → Polynomial L) (hp : ∀ j, p j ≠ 0) (bound : ι → ℕ) (residual : ℕ) :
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
    ∀ select : ∀ j, O j → L, (∀ j y, (p j).IsRoot (select j y)) →
      (∀ j t, (p j).IsRoot t → Finite {y : O j // select j y = t} ∧
        Nat.card {y : O j // select j y = t} ≤ bound j) →
      Finite C → Nat.card C ≤ residual →
      Finite Z ∧ Nat.card Z ≤ (∑ j, (p j).natDegree * bound j) + residual := by
  intro D π S i Y Z eval C O select root fib hc hc'
  exact retainedBaseChangeBoundNative93 a u b V disj (fun j => (p j).natDegree * bound j)
    residual (fun j => rationalSelectorBoundNative94 (p j) (hp j) (select j)
      (root j) (bound j) (fib j)) hc hc'

#print axioms retainedSelectorNative94
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
