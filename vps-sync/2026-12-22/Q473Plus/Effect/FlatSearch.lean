import Q473Plus.Effect.OpenImageCount
import Q473Plus.Effect.FlatBranches
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {P : Ranked K → Prop} {a b : Subtype P}
theorem handles.flatSearch (F : GeometricFamily K) (U : F.X.Opens) (V : F.B.Opens)
    (e : U ≤ F.π ⁻¹ᵁ V) {T : Scheme.{0}}
    (q : (F.openImage U V e).X ⟶ T) (f : T ⟶ (F.openImage U V e).B)
    [IsFinite f] [AlgebraicGeometry.Flat f] (d : ℕ)
    (factor : q ≫ f = (F.openImage U V e).π)
    (bd : ∀ y, (F.openImage U V e).valid y → f.finrank (y (IsLocalRing.closedPoint K)) ≤ d)
    (same : b.val.family = (F.openImage U V e).overBranches q f)
    (hr : b.val.r ≤ a.val.r) (hd : b.val.r = a.val.r → b.val.d ≤ a.val.d)
    (s : Candidate (Subtype P)) (geom : realizedStep P b s)
    (drop : Candidate.decreases (measure P) b s = true)
    {p r : Strata (Smaller (measure P) a)}
    (base : handles a (F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩) p)
    (residual : handles a (F.overHitComplement U V) r) :
    handles a F (.add p (.add (.cover d
      ((Candidate.compile (measure P) b s drop).reindex (widen hr hd))) r)) := by
  have passed := (handles.search s geom drop).move hr hd
  rw [same] at passed
  exact handles.openImageCount F U V e base
    (handles.finiteBranches _ q f factor passed d
      (fun y hy => finiteFlat_charts f d y (bd y hy))) residual
#print axioms handles.flatSearch
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
