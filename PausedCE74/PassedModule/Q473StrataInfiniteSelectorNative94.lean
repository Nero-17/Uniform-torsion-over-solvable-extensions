import Q473StrataRationalSelectorNative94
import Q473StrataInfiniteRetainedNative93
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem infiniteSelectorNative94 {K L : Type} [Field K] [Field L]
    (a : Ranked K) {T : Scheme} (u : T ⟶ a.family.B)
    (b : Spec (CommRingCat.of L) ⟶ T) {ι : Type} [Fintype ι]
    (V : ι → Set a.family.X) (disj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (p : ι → Polynomial L) (hp : ∀ j, p j ≠ 0) :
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
      Infinite Z → Finite C →
      ∃ j t, (p j).IsRoot t ∧ Infinite {y : O j // select j y = t} := by
  intro D π S i Y Z eval C O select root hz hc
  obtain ⟨j,hj⟩ := ((infiniteRetainedNative93 a u b V disj).mp hz).resolve_right
    (fun h => (not_finite_iff_infinite.mpr h) hc)
  by_contra hn
  have fin (t : L) (ht : (p j).IsRoot t) : Finite {y : O j // select j y = t} := by
    by_contra h
    exact hn ⟨j,t,ht,not_finite_iff_infinite.mp h⟩
  exact (not_finite_iff_infinite.mpr hj)
    (rationalSelectorSumNative94 (p j) (hp j) (select j) (root j) fin).1

#print axioms infiniteSelectorNative94
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
