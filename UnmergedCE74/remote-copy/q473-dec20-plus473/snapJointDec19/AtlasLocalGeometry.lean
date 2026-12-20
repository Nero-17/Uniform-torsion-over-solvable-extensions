import AtlasLocalActual
import AtlasLocalIntegralTrees
import AtlasRecursiveTree
import AtlasRegularLocal
import AtlasActualAffine
import AtlasIntegralTrees
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
set_option maxHeartbeats 3600000
theorem atlasLocalGeometry {k : Type} [Field k] [CharZero k] [Encodable k] [DecidableEq k] (a : Ranked k) [NoetherianSpace a.family.X]
    [LocallyOfFiniteType a.family.t] [LocallyOfFiniteType a.family.π] [IsAffine a.family.B]
    {D : ℕ} (dim : topologicalKrullDim a.family.B ≤ D)
    (ha : AtlasLocal a)
    {ι κ : Type} [Finite ι] [Finite κ]
    (U : ι → a.family.X.Opens) (Z : ι → Closeds a.family.X)
    (V : κ → a.family.B.Opens) (W : κ → Closeds a.family.B)
    (total : ∀ x : a.family.X, x ∈ a.family.total ↔ ∃ i, x ∈ U i ∧ x ∈ Z i)
    (base : ∀ b : a.family.B, b ∈ a.family.base ↔ ∃ i, b ∈ V i ∧ b ∈ W i)
    (hd : D < a.d)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    (hr : 0 < a.r)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked k) (m : ℕ), d.r = a.r → d.d = a.d →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → AtlasPowerMap d) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  apply atlasLocalIntegralTrees a dim ha U Z V W total base hd ih
  intro b br bd ib ix af dom tb pb db fib ab gb
  have ihb : ∀ c : Smaller rank b, AtlasLocal c.val → ∃ m, Tree c.val m := by
    intro c hc
    have h := c.property
    change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (b.r,b.d) at h
    rw [br,bd] at h
    exact ih ⟨c.val,h⟩ hc
  apply atlasLocalActual b gb ihb fib D db (hd.trans_eq bd.symm) (hr.trans_eq br.symm)
    solvers citations ext
  intro d m r s
  exact model d m (r.trans br) (s.trans bd)
#print axioms atlasLocalGeometry
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

