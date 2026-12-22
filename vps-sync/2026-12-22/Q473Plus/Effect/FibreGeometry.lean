import Q473Plus.Effect.ClosedOverOpen
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Q473Plus.Effect.RealizedBranch
import Q473Plus.Effect.StageDimension
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {K : Type} [Field K] (F : GeometricFamily K)
  (op : IsOpen F.base) (cl : IsClosed F.total)

theorem closedOverOpen_t_lft [LocallyOfFiniteType F.t] :
    LocallyOfFiniteType (F.closedOverOpen op cl).t := by
  change LocallyOfFiniteType ((F.openBase op).ι ≫ F.t)
  infer_instance

theorem closedOverOpen_π_lft [LocallyOfFiniteType F.π] :
    LocallyOfFiniteType (F.closedOverOpen op cl).π := by
  change LocallyOfFiniteType (pullback.fst (F.openBase op).ι ((F.totalIdeal cl).subschemeι ≫ F.π))
  infer_instance

theorem closedOverOpen_π_proper [IsProper F.π] :
    IsProper (F.closedOverOpen op cl).π := by
  change IsProper (pullback.fst (F.openBase op).ι ((F.totalIdeal cl).subschemeι ≫ F.π))
  infer_instance
end Q473Plus.Effect.Payload.GeometricFamily
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {K : Type} [Field K] (F : GeometricFamily K)
    (op : IsOpen F.base) (cl : IsClosed F.total)

theorem closedOverOpen_reduced :
    AlgebraicGeometry.IsReduced (F.closedOverOpen op cl).X := by
  have : AlgebraicGeometry.IsReduced (F.totalIdeal cl).subscheme :=
    vanishingSubscheme_reduced (⟨F.total,cl⟩ : TopologicalSpace.Closeds F.X)
  change AlgebraicGeometry.IsReduced (pullback (F.openBase op).ι ((F.totalIdeal cl).subschemeι ≫ F.π))
  exact isReduced_of_isOpenImmersion
    (pullback.snd (F.openBase op).ι ((F.totalIdeal cl).subschemeι ≫ F.π))

theorem closedOverOpen_integral [IsIntegral F.B] (hn : F.base.Nonempty) :
    IsIntegral (F.closedOverOpen op cl).B := by
  have : Nonempty (F.openBase op).toScheme := hn.to_subtype
  change IsIntegral (F.openBase op).toScheme
  exact isIntegral_of_isOpenImmersion (F.openBase op).ι

end Q473Plus.Effect.Payload.GeometricFamily
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ} (s : Stage a n) (h : s.Valid) (i : Fin n)
set_option maxHeartbeats 2500000

theorem Stage.realizedFibreBounds :
    let F := (s.realizedBranch h (some i)).val.family
    topologicalKrullDim F.B < s.D i.val ∧
    (∀ b, topologicalKrullDim ↥(F.π ⁻¹' {b}) < a.r.pred) ∧
    topologicalKrullDim F.X ≤ (↑a.r.pred + 1) * ↑(s.D i.val) + ↑a.r.pred := by
  let F := (s.realizedBranch h (some i)).val.family
  have bd : topologicalKrullDim F.B < s.D i.val :=
    (s.branch h (some i)).val.actual_base_dim (h.op i.val i.isLt.le).1 (h.op _ i.isLt).1.isClosed_compl
  have fd : ∀ b, topologicalKrullDim ↥(F.π ⁻¹' {b}) < a.r.pred :=
    (s.branch h (some i)).val.actual_fibre_dim (h.op i.val i.isLt.le).1 (h.op _ i.isLt).1.isClosed_compl
  refine ⟨bd,fd,(dimensionOfFibres F.π F.π.continuous a.r.pred (fun b => (fd b).le)).trans ?_⟩
  gcongr

theorem Stage.realizedFibreProper [IsProper a.family.π] :
    IsProper (s.realizedBranch h (some i)).val.family.π := by
  let F := a.family.powers.fibrePart s.V i.val
  have : IsProper F.π := by
    change IsProper (pullback.fst (a.family.stage i.val).2 a.family.π)
    infer_instance
  exact F.closedOverOpen_π_proper (h.op i.val i.isLt.le).1 (h.op _ i.isLt).1.isClosed_compl

theorem Stage.realizedFibreGeometry [Smooth a.family.π] [LocallyOfFiniteType a.family.t]
    [GeometricallyIntegral a.family.π] [IsIntegral a.family.B] :
    let F := (s.realizedBranch h (some i)).val.family
    F.base = Set.univ ∧ F.total = Set.univ ∧
    LocallyOfFiniteType F.t ∧ LocallyOfFiniteType F.π ∧
    IsIntegral F.B ∧ AlgebraicGeometry.IsReduced F.X := by
  let F := a.family.powers.fibrePart s.V i.val
  have noeth : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  have : IsIntegral F.B := powerIntegral a.family i.val
  have : LocallyOfFiniteType F.t := powerLocallyFinite a.family i.val
  have : LocallyOfFiniteType F.π := inferInstanceAs (LocallyOfFiniteType (a.family.powers.p i.val))
  have op : IsOpen F.base := (h.op i.val i.isLt.le).1
  have cl : IsClosed F.total := (h.op _ i.isLt).1.isClosed_compl
  exact ⟨rfl,rfl,F.closedOverOpen_t_lft op cl,F.closedOverOpen_π_lft op cl,
    F.closedOverOpen_integral op cl (h.op i.val i.isLt.le).2, F.closedOverOpen_reduced op cl⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
