import Q473.Division.SimpleComplete
import Q473.Division.SplittingChange
import Q473.DepthBridge.GeometricDimension
import Q473.CountBridge.RankNat

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

theorem simple_of_dimension_one {k : Type} [Field k] [IsAlgClosed k]
    (A : AbelianVariety k) (hd : A.dim = 1) : SimpleOverClosure A := by
  refine ⟨by omega, ?_⟩
  intro B hB f _
  have hzero : B.dim = 0 := by omega
  have := abelian_irreducible B
  have : IsProper B.obj.hom := B.proper
  let z : CMBasePoint k ⟶ B.obj := (0 : B.sections (CMBasePoint k))
  have hc : IsClosed {z.left (IsLocalRing.closedPoint k)} :=
    (pointEquivClosedPoint B.obj.hom ⟨z.left, z.w⟩).property
  have hu : ({z.left (IsLocalRing.closedPoint k)} : Set B.obj.left) = Set.univ := by
    by_contra hn
    have ht := Q473.CountBridge.dim_lt_of_closed hc hn B.dim_eq
    rw [B.dim_eq, hzero, Nat.cast_zero] at ht
    exact (not_le_of_gt ht) (Q473.CountBridge.dim_nonneg_of_point ⟨_, rfl⟩)
  apply AddMonoidHom.ext
  intro x
  have hx : x = 0 := by
    let p : CMBasePoint k ⟶ B.obj := x
    change p = z
    ext1
    apply ext_of_apply_closedPoint_eq B.obj.hom p.w z.w
    change p.left (IsLocalRing.closedPoint k) ∈ ({z.left (IsLocalRing.closedPoint k)} : Set B.obj.left)
    rw [hu]
    trivial
  rw [hx]
  exact map_zero f

theorem poincareSplitting_of_dimension_one {K : Type} [Field K] [CharZero K]
    (A : AbelianVariety K) (hd : A.dim = 1) : PoincareSplitting A := by
  intro B f hB hrep hf
  obtain ⟨P, hP⟩ := exists_geometric_pullback A
  obtain ⟨g, hg⟩ := SplittingChange.represent P f hrep
  have hne : g.app (CMBasePoint _) ≠ 0 := by
    intro hz
    apply hf
    apply AddMonoidHom.ext
    intro x
    rw [← hg x, hz]
    exact map_zero (SplittingChange.sections P (𝟙 (geometricSpec K)))
  obtain ⟨n, r, hn, hr⟩ := simpleQuasiInverse (AlgebraicClosure K) B P.variety hB.1
    (simple_of_dimension_one P.variety (hP.trans hd)) g hne
  refine ⟨n, SplittingChange.maps P g r, hn, AddMonoidHom.ext hg, ?_⟩
  intro x
  change r.app (CMBasePoint _) ((SplittingChange.sections P (𝟙 (geometricSpec K))).symm
    (f x)) = n • x
  let e := SplittingChange.sections P (𝟙 (geometricSpec K))
  have hx : e.symm (f x) = g.app (CMBasePoint _) x :=
    (congrArg e.symm (hg x).symm).trans (e.symm_apply_apply _)
  exact (congrArg (r.app (CMBasePoint _)) hx).trans
    (congrArg (fun a : GroundMap B B => a.app (CMBasePoint _) x) hr)

end Q473.Division
