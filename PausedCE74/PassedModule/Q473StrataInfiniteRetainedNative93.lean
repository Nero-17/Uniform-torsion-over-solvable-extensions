import Q473StrataRetainedBaseChangeBoundNative93
import Q473StrataInfiniteBaseChangeNative93
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem infiniteRetainedNative93 {K L : Type} [Field K] [Field L]
    (a : Ranked K) {T : Scheme} (u : T ⟶ a.family.B)
    (b : Spec (CommRingCat.of L) ⟶ T) {ι : Type} [Fintype ι]
    (V : ι → Set a.family.X) (disj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    :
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
    Infinite Z ↔ (∃ j, Infinite {y : Y // eval y ∈ V j}) ∨ Infinite C := by
  intro D π S i Y Z eval C
  constructor
  · intro hz
    by_contra hn
    have fin (A : Type) (h : ¬ Infinite A) : Finite A := by
      by_contra h'
      exact h (not_finite_iff_infinite.mp h')
    have hpieces : ∀ j, Finite {y : Y // eval y ∈ V j} :=
      fun j => fin _ (fun h => hn (Or.inl ⟨j,h⟩))
    have hc : Finite C := fin _ (fun h => hn (Or.inr h))
    have ho := (disjointSlicesNative93 eval V disj hpieces).1
    exact (not_finite_iff_infinite.mpr hz)
      (reductionBaseChangeCountNative83 a u b (⋃ j, V j) ho hc).1
  · intro h
    rcases h with ⟨j,hj⟩ | hc
    · apply infiniteBaseChangeNative93 a u b (V j)
      exact Or.inl hj
    · exact infiniteBaseChangeNative93 a u b (⋃ j, V j) (Or.inr hc)

#print axioms infiniteRetainedNative93
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
