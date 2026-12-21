import Q473StrataSameB
import SearchOpenTransfer
import AtlasSourceIntegral

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5000

theorem sameSmoothPowerReducedBranch {k : Type} [Field k] [CharZero k]
    (a : Ranked k) (ha : AtlasLocal a) [IsReduced a.family.B] [PreirreducibleSpace a.family.B]
    {D m : ℕ} (dim : topologicalKrullDim a.family.B ≤ D) (lt : D < a.d)
    (refs : SchemeCitations)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ n, Tree c.val n)
    (gi : GeometricallyIntegral a.family.π)
    (sd : SmoothOfRelativeDimension m a.family.π)
    (fibre : ∀ x, topologicalKrullDim ↥(a.family.π ⁻¹' {x}) < a.r) :
    (∃ n, Tree a n) ∨
    ∃ (V : a.family.B.Opens) (b : Ranked k), Nonempty V ∧ IsAffineOpen V ∧
      b.family = a.family.rebase V.ι ∧ b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b ∧
      Smooth b.family.t ∧ GeometricallyIntegral b.family.t ∧
      (∃ y, b.family.valid y) ∧ GeometricallyIntegral b.family.π ∧
      SmoothOfRelativeDimension m b.family.π ∧
      (∀ x, topologicalKrullDim ↥(b.family.π ⁻¹' {x}) < b.r) ∧
      (∀ (j : ℕ) (L : Type) [Field L] [Algebra k L],
        IsIntegral (pullback (b.family.powers.q j ≫ b.family.t)
          (Spec.map (CommRingCat.ofHom (algebraMap k L))))) ∧
      (∀ n, Tree b n → ∃ q, Tree a (max n q)) := by
  classical
  by_cases live : ∃ y, a.family.valid y
  · obtain ⟨y,hy⟩ := live
    letI : Nonempty a.family.B := ⟨y (IsLocalRing.closedPoint k)⟩
    letI : IrreducibleSpace a.family.B := by
      constructor <;> first | infer_instance | exact y (IsLocalRing.closedPoint k) | exact ⟨y (IsLocalRing.closedPoint k)⟩
    letI : IsIntegral a.family.B := isIntegral_of_irreducibleSpace_of_isReduced a.family.B
    exact sameSmoothPowerBranch a ha dim lt refs ih gi sd fibre
  · left
    refine ⟨0,Tree.node a (.finite 0) ?_ (fun _ => none) 0 rfl ?_⟩
    · rintro j ⟨x,hx,_⟩
      exact (live ⟨x,hx⟩).elim
    · intro c hc
      cases hc

#print axioms sameSmoothPowerReducedBranch
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

