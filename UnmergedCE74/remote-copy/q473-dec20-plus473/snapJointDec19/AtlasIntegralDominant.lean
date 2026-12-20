import AtlasAssembleClosed
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.IdealSheafData TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem atlasIntegralDominant {K : Type} [Field K] (a : Ranked K)
    [NoetherianSpace a.family.B] [IsAffine a.family.X] [IsLocallyNoetherian a.family.X]
    {D : ℕ} (hd : D < a.d) (dim : topologicalKrullDim a.family.B ≤ D)
    (good : a.family.FibreAt ℂ)
    (ih : ∀ c : Smaller rank a, c.val.family.FibreAt ℂ → ∃ m, Tree c.val m)
    (step : ∀ b : Ranked K, b.r = a.r → b.d = a.d →
      IsIntegral b.family.B → IsIntegral b.family.X → IsAffine b.family.X →
      IsDominant b.family.π → ∀ h : ComplexPromised b, ComplexPromisedStep ⟨b,h⟩) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  apply atlasAssembleClosed a good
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
  have ihb : ∀ c : Smaller rank b, c.val.family.FibreAt ℂ → ∃ m, Tree c.val m := by
    intro c hc
    have h := c.property
    change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (b.r,b.d) at h
    rw [hr,hd'] at h
    exact ih ⟨c.val,h⟩ hc
  have br : IrreducibleSpace b.family.B := irreducibleSpace_of_isIntegral _
  suffices h : ∃ m, Tree b m ∧ Degree.familyBound b.family m by
    obtain ⟨m,t,_⟩ := h
    exact ⟨m,t⟩
  apply atlasPromisedTree b gb ihb (S := Γ(b.family.X,⊤)) b.family.X.isoSpec
    (hd.trans_eq hd'.symm) db
  intro q hq j dom c hc cr cd gc
  haveI : q.IsPrime := hq.1.1
  refine step c (cr.trans hr) (cd.trans hd') ?_ ?_ ?_ ?_ gc
  · rw [hc]; exact ib
  · rw [hc]; exact inferInstanceAs (IsIntegral (Spec (CommRingCat.of (Γ(b.family.X,⊤) ⧸ q))))
  · rw [hc]; exact inferInstanceAs (IsAffine (Spec (CommRingCat.of (Γ(b.family.X,⊤) ⧸ q))))
  · rw [hc]; exact dom

#print axioms atlasIntegralDominant
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
