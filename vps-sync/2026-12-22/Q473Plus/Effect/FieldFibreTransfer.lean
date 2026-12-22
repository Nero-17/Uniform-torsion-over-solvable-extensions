import Q473Plus.Effect.SpreadDimension
import Q473Plus.Effect.RankedChartFamily
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order TopologicalSpace
open scoped TensorProduct
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 3200
private theorem affine_base_dim {K E : Type} [Field K] [Field E] (R : CommRingCat.{0}) (g : Spec R ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType g] (i : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of K)) : topologicalKrullDim ↥(pullback i g) ≤ topologicalKrullDim (Spec R) := by
 let : Algebra K E := (Spec.preimage i).hom.toAlgebra
 let : Algebra K R := (Spec.preimage g).hom.toAlgebra
 have ft : (Spec.preimage g).hom.FiniteType := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mp (by rw [Spec.map_preimage]; infer_instance)
 have : Algebra.FiniteType K R := RingHom.finiteType_algebraMap.mp ft
 obtain ⟨a,ha,h⟩ := spread_dimension K K R
 let e : pullback i g ≅ Spec (CommRingCat.of (E ⊗[K] R)) := pullback.congrHom (Spec.map_preimage i).symm (Spec.map_preimage g).symm ≪≫ pullbackSpecIso K E R
 exact (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).le.trans ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (E ⊗[K] R)).le.trans ((h E ((map_ne_zero _).mpr ha)).trans ((ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.rid K K R).toRingEquiv).le.trans (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).ge)))

attribute [local instance] specializationOrder in
private theorem base_dim {K E : Type} [Field K] [Field E] {Z : Scheme.{0}} (g : Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType g] (i : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of K)) : topologicalKrullDim ↥(pullback i g) ≤ topologicalKrullDim Z := by
  unfold topologicalKrullDim
  rw [krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := ↥(pullback i g))), krullDim_eq_iSup_coheight]
  apply iSup_le
  intro z
  let y := pullback.snd i g z
  let j := Z.affineCover.f (Z.affineCover.idx y)
  have : IsOpenImmersion j := by unfold j; infer_instance
  have : LocallyOfFiniteType j := by infer_instance
  have hj : LocallyOfFiniteType (j ≫ g) := by infer_instance
  have h : z ∈ Set.range (pullback.fst (pullback.snd i g) j) := by
    rw [Scheme.Pullback.range_fst]
    exact Z.affineCover.covers y
  obtain ⟨w,hw⟩ := h
  rw [← hw, Topology.IsOpenEmbedding.coheight_eq (x := w) _ (pullback.fst (pullback.snd i g) j).isOpenEmbedding]
  refine (coheight_le_krullDim w).trans ?_
  rw [← krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := ↥(pullback (pullback.snd i g) j)))]
  let e := pullbackLeftPullbackSndIso i g j
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).le.trans ((@affine_base_dim K E _ _ (Z.affineOpenCover.X (Z.affineCover.idx y)) (j ≫ g) hj i).trans j.isOpenEmbedding.isInducing.topologicalKrullDim_le)

theorem fieldFibreBound_of_topological {Y X : Scheme.{0}} (f : Y ⟶ X) [LocallyOfFiniteType f] {r : ℕ} (bd : ∀ b, topologicalKrullDim ↥(f ⁻¹' {b}) < r) (E : Type) [Field E] (x : Spec (CommRingCat.of E) ⟶ X) : topologicalKrullDim ↥(pullback x f) ≤ r.pred := by
  let b := x (IsLocalRing.closedPoint E)
  let t := X.fromSpecResidueField b
  let i := Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo x))
  have hi : i ≫ t = x := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField E X x
  let e : pullback i (pullback.fst t f) ≅ pullback x f :=
    pullbackRightPullbackFstIso t f i ≪≫ pullback.congrHom hi rfl
  have ht : topologicalKrullDim ↥(pullback t f) < r :=
    lt_of_eq_of_lt (IsHomeomorph.topologicalKrullDim_eq _ ((pullbackSymmetry t f).hom.homeomorph.trans (f.fiberHomeo b)).isHomeomorph) (bd b)
  have h := ((IsHomeomorph.topologicalKrullDim_eq _ e.inv.homeomorph.isHomeomorph).le.trans (base_dim (K := X.residueField b) (E:=E) (pullback.fst t f) i)).trans_lt ht
  unfold topologicalKrullDim at h ⊢
  have hh := Order.krullDim_lt_coe_iff.mp h
  unfold Order.krullDim
  exact iSup_le fun l => Nat.cast_le.mpr (Nat.le_pred_of_lt (hh l))
#print axioms fieldFibreBound_of_topological
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
