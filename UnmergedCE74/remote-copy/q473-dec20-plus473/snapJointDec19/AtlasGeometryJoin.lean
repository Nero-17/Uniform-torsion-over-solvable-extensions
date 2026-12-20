import AtlasActualAffine
import AtlasIntegralTrees
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
set_option maxHeartbeats 3600000
theorem atlasGeometryJoin {k : Type} [Field k] [CharZero k] [Encodable k] [DecidableEq k] (a : Ranked k) [NoetherianSpace a.family.X]
    [LocallyOfFiniteType a.family.t] [LocallyOfFiniteType a.family.π] [IsAffine a.family.B]
    {D : ℕ} (dim : topologicalKrullDim a.family.B ≤ D)
    (good : a.family.FibreAt ℂ)
    {ι κ : Type} [Finite ι] [Finite κ]
    (U : ι → a.family.X.Opens) (Z : ι → Closeds a.family.X)
    (V : κ → a.family.B.Opens) (W : κ → Closeds a.family.B)
    (total : ∀ x : a.family.X, x ∈ a.family.total ↔ ∃ i, x ∈ U i ∧ x ∈ Z i)
    (base : ∀ b : a.family.B, b ∈ a.family.base ↔ ∃ i, b ∈ V i ∧ b ∈ W i)
    (hd : D < a.d)
    (ih : ∀ c : Smaller rank a, c.val.family.FibreAt ℂ → ∃ m, Tree c.val m)
    (hr : 0 < a.r)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked k) (m : ℕ), d.r = a.r → d.d = a.d →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → AtlasPowerMap d) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  apply atlasIntegralTrees a dim good U Z V W total base hd ih
  intro b br bd ib ix af dom tb pb db fib ab gb
  apply atlasActualAffine b gb fib D db (hd.trans_eq bd.symm) (hr.trans_eq br.symm)
    solvers citations ext
  intro d m r s
  exact model d m (r.trans br) (s.trans bd)
#print axioms atlasGeometryJoin
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
