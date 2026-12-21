import Q473StrataDisjointSlicesNative93
import Q473StrataReductionBaseChangeCountNative83
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem retainedBaseChangeBoundNative93 {K L : Type} [Field K] [Field L]
    (a : Ranked K) {T : Scheme} (u : T ⟶ a.family.B)
    (b : Spec (CommRingCat.of L) ⟶ T) {ι : Type} [Fintype ι]
    (V : ι → Set a.family.X) (disj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (bound : ι → ℕ) (residual : ℕ) :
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
    (∀ j, Finite {y : Y // eval y ∈ V j} ∧ Nat.card {y : Y // eval y ∈ V j} ≤ bound j) →
      Finite C → Nat.card C ≤ residual → Finite Z ∧ Nat.card Z ≤ (∑ j, bound j) + residual := by
  intro D π S i Y Z eval C pieces hc hc'
  obtain ⟨ho,eq⟩ := disjointSlicesNative93 eval V disj (fun j => (pieces j).1)
  obtain ⟨hz,hz'⟩ := reductionBaseChangeCountNative83 a u b (⋃ j, V j) ho hc
  refine ⟨hz,?_⟩
  rw [hz']
  exact Nat.add_le_add (eq.le.trans (Finset.sum_le_sum fun j _ => (pieces j).2)) hc'

#print axioms retainedBaseChangeBoundNative93
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
