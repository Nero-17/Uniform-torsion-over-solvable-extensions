import AtlasRecursiveGeometry
import Q473Plus.Effect.CutCoefficient
namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
variable {K J : Type} [Field K] [Finite J]

private theorem cutUniv (X : Scheme.{0}) : AtlasFiniteSet (X := X) Set.univ := by
  refine ⟨Unit,inferInstance,fun _ => ⊤,fun _ => ⊤,fun x => ?_⟩
  exact ⟨fun _ => ⟨(),trivial,trivial⟩,fun _ => trivial⟩

theorem atlasCut (E : Set (MvPolynomial J K)) (d : ℕ)
    (good : (cutRanked E d).family.FibreAt ℂ) : AtlasLocal (cutRanked E d) := by
  let G := coefficientFamily E d
  let F := goodPiece E d
  let v := goodOpen K J d
  have tg : LocallyOfFiniteType G.t := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have pg : LocallyOfFiniteType G.π := by
    let f := MvPolynomial.rename (R := K) (Sum.inl : Fin d → Fin d ⊕ J × Fin d)
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom f.toRingHom))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    change f.toRingHom.FiniteType
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K (MvPolynomial (Fin d) K))
    have comm : f.toRingHom.comp (algebraMap K (MvPolynomial (Fin d) K)) =
        algebraMap K (MvPolynomial (Fin d ⊕ J × Fin d) K) := f.comp_algebraMap
    rw [comm]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have ft : LocallyOfFiniteType F.t := tg
  have fp : LocallyOfFiniteType F.π := inferInstanceAs (LocallyOfFiniteType (v.ι ≫ G.π))
  have cg : CompactSpace G.X := inferInstanceAs (CompactSpace (Spec (CommRingCat.of (MvPolynomial (Fin d ⊕ J × Fin d) K))))
  have cb : CompactSpace F.B := inferInstanceAs (CompactSpace (Spec (CommRingCat.of (MvPolynomial (Fin d) K))))
  have nb : IsLocallyNoetherian G.B := LocallyOfFiniteType.isLocallyNoetherian G.t
  have nx : IsLocallyNoetherian G.X := LocallyOfFiniteType.isLocallyNoetherian G.π
  have sx : AlgebraicGeometry.IsNoetherian G.X := by constructor
  have nB : IsLocallyNoetherian F.B := nb
  have sb : AlgebraicGeometry.IsNoetherian F.B := by constructor
  have cx : CompactSpace F.X := v.ι.isEmbedding.toHomeomorph.symm.compactSpace
  have nX : IsLocallyNoetherian F.X := LocallyOfFiniteType.isLocallyNoetherian F.π
  have sX : AlgebraicGeometry.IsNoetherian F.X := by constructor
  have op : IsOpen F.base := isOpen_univ
  have cl : IsClosed F.total := goodPiece_closed E d
  let U := F.openBase op
  let j := (F.totalIdeal cl).subschemeι
  have compactB : CompactSpace U.toScheme := U.ι.isEmbedding.toHomeomorph.symm.compactSpace
  have compactX : CompactSpace (F.closedOverOpen op cl).X :=
    (j.isEmbedding.comp (pullback.snd U.ι (j ≫ F.π)).isEmbedding).toHomeomorph.symm.compactSpace
  refine ⟨good,F.closedOverOpen_t_lft op cl,F.closedOverOpen_π_lft op cl,
    compactX,compactB,cutUniv _,cutUniv _,?_⟩
  have closed : IsClosed (cutRanked E d).family.base := isClosed_univ
  rw [closed.closure_eq]
  exact (cutRanked E d).base_dim
#print axioms atlasCut
end Q473Plus.Effect.Degree
