import Q473StrataRetainedBaseChangeBoundNative93
import Q473StrataSharedDegreeNative105
import Q473StrataFiniteHeightNative102
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem retainedHeightNative105 {K L : Type} [Field K] [Field L]
    (a : Ranked K) {T : Scheme} (u : T ⟶ a.family.B)
    (b : Spec (CommRingCat.of L) ⟶ T) {ι : Type} [Fintype ι]
    (V : ι → Set a.family.X) (disj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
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
    (∀ j, recursiveRootNative100 n (ds j) (O j)) →
      Finite C → Nat.card C ≤ residual →
      ∃ M H : ℕ, 1 ≤ M ∧ (∀ j, ∀ d ∈ ds j, d ≤ M) ∧
        Finite Z ∧ Nat.card Z ≤ (∑ _j : ι, M ^ H * n) + residual := by
  intro D π S i Y Z eval C O cert hc hc'
  obtain ⟨M,hM,hd⟩ := sharedDegreeNative105 ds
  obtain ⟨H,h⟩ := finiteHeightNative102 ds O n M hM hd cert
  exact ⟨M,H,hM,hd,retainedBaseChangeBoundNative93 a u b V disj (fun _ => M ^ H * n)
    residual h hc hc'⟩
#print axioms retainedHeightNative105
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
