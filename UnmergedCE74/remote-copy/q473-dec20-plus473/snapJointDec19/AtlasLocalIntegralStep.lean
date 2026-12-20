import AtlasLocalPieces
import AtlasLocalClosed
import AtlasNoetherian
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.IdealSheafData TopologicalSpace Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

private theorem atlasLocalPullbackWhole {X Y B : Scheme.{0}} (u : Y ⟶ B) [IsClosedImmersion u]
    (f : X ⟶ B) (y : Y) :
    topologicalKrullDim ↥((pullback.fst u f) ⁻¹' {y}) ≤ topologicalKrullDim ↥(f ⁻¹' {u y}) := by
  let l : ↥((pullback.fst u f) ⁻¹' {y}) → ↥(f ⁻¹' {u y}) := fun x =>
    ⟨pullback.snd u f x.val,by
      change f (pullback.snd u f x.val) = u y
      have eq : pullback.fst u f x.val = y := x.property
      exact congr($(pullback.condition (f := u) (g := f)) x.val).symm.trans (congrArg u eq)⟩
  have emb : IsInducing l := by
    apply IsInducing.subtypeVal.of_comp_iff.mp
    exact (pullback.snd u f).isEmbedding.isInducing.comp IsInducing.subtypeVal
  exact emb.topologicalKrullDim_le

theorem atlasLocalIntegralStep {K : Type} [Field K] (a : Ranked K)
    [NoetherianSpace a.family.B] [IsAffine a.family.X] [IsLocallyNoetherian a.family.X]
    [LocallyOfFiniteType a.family.t] [LocallyOfFiniteType a.family.π]
    (fib : ∀ z, topologicalKrullDim ↥(a.family.π ⁻¹' {z}) < a.r)
    {D : ℕ} (hd : D < a.d) (dim : topologicalKrullDim a.family.B ≤ D)
    (ha : AtlasLocal a)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    (step : ∀ b : Ranked K, b.r = a.r → b.d = a.d →
      IsIntegral b.family.B → IsIntegral b.family.X → IsAffine b.family.X →
      IsDominant b.family.π → LocallyOfFiniteType b.family.t → LocallyOfFiniteType b.family.π →
      topologicalKrullDim b.family.B ≤ D → (∀ z, topologicalKrullDim ↥(b.family.π ⁻¹' {z}) < b.r) →
      (IsAffine a.family.B → IsAffine b.family.B) → AtlasLocal b → ∃ m, Tree b m) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  apply atlasAssembleClosed a ha.good
  intro Z _ b hb hr hd' gb ib
  let u := (vanishingIdeal Z).subschemeι
  have af : IsAffine b.family.X := by
    rw [hb]
    exact isAffine_of_isAffineHom (pullback.snd u a.family.π)
  have noeth : IsLocallyNoetherian b.family.X := by
    rw [hb]
    exact LocallyOfFiniteType.isLocallyNoetherian (pullback.snd u a.family.π)
  have rn : IsNoetherianRing Γ(b.family.X,⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top _⟩
  have db : topologicalKrullDim b.family.B ≤ D := by
    rw [hb]
    exact (a.family.closedRebaseDim Z).trans
      ((topologicalKrullDim_subspace_le _ (Z : Set ↥a.family.B)).trans dim)
  have tb : LocallyOfFiniteType b.family.t := by
    rw [hb]
    exact inferInstanceAs (LocallyOfFiniteType (u ≫ a.family.t))
  have pb : LocallyOfFiniteType b.family.π := by
    rw [hb]
    exact inferInstanceAs (LocallyOfFiniteType (pullback.fst u a.family.π))
  have fb : ∀ z, topologicalKrullDim ↥(b.family.π ⁻¹' {z}) < a.r := by
    rw [hb]
    exact fun z => lt_of_le_of_lt (atlasLocalPullbackWhole u a.family.π z) (fib _)
  have ab : IsAffine a.family.B → IsAffine b.family.B := by
    intro ha
    rw [hb]
    exact isAffine_of_isAffineHom u
  have ihb : ∀ c : Smaller rank b, AtlasLocal c.val → ∃ m, Tree c.val m := by
    intro c hc
    have h := c.property
    change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (b.r,b.d) at h
    rw [hr,hd'] at h
    exact ih ⟨c.val,h⟩ hc
  have br : IrreducibleSpace b.family.B := irreducibleSpace_of_isIntegral _
  suffices h : ∃ m, Tree b m ∧ Degree.familyBound b.family m by
    obtain ⟨m,t,_⟩ := h
    exact ⟨m,t⟩
  have lb : AtlasLocal b := ha.closed Z hb (lt_of_le_of_lt (topologicalKrullDim_subspace_le _ (Z : Set ↥a.family.B)) (lt_of_le_of_lt dim (Nat.cast_lt.mpr (hd.trans_eq hd'.symm))))
  apply atlasLocalPieces b lb ihb (S := Γ(b.family.X,⊤)) b.family.X.isoSpec
    (hd.trans_eq hd'.symm) db
  intro q hq j dom c hc cr cd gc
  haveI : q.IsPrime := hq.1.1
  have ci : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk q))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have cj : IsClosedImmersion j := by unfold j; infer_instance
  refine step c (cr.trans hr) (cd.trans hd') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ gc
  · rw [hc]; exact ib
  · rw [hc]; exact inferInstanceAs (IsIntegral (Spec (CommRingCat.of (Γ(b.family.X,⊤) ⧸ q))))
  · rw [hc]; exact inferInstanceAs (IsAffine (Spec (CommRingCat.of (Γ(b.family.X,⊤) ⧸ q))))
  · rw [hc]; exact dom

  · rw [hc]; exact tb
  · rw [hc]; exact inferInstanceAs (LocallyOfFiniteType (j ≫ b.family.π))
  · rw [hc]; exact db
  · rw [hc,cr,hr]
    intro z
    let l : ↥((j ≫ b.family.π) ⁻¹' {z}) → ↥(b.family.π ⁻¹' {z}) :=
      fun x => ⟨j x.val,x.property⟩
    have emb : IsInducing l := by
      apply IsInducing.subtypeVal.of_comp_iff.mp
      exact j.isEmbedding.isInducing.comp IsInducing.subtypeVal
    exact lt_of_le_of_lt emb.topologicalKrullDim_le (fb z)
  · rw [hc]; exact ab
#print axioms atlasLocalIntegralStep
end Q473Plus.Effect.Payload.GeometricFamily.Ranked


