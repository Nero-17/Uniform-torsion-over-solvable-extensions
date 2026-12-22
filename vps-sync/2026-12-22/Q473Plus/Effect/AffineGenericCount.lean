import Q473Plus.Effect.BranchFiber
import Q473Plus.Effect.AffineImageIso
import Q473Plus.Effect.AwayFraction
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open Q473Plus.Effect.RelativeConstants
open IntermediateField CategoryTheory AlgebraicGeometry PrimeSpectrum
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
  [Algebra.EssFiniteType K L]
variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
  [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
variable {k : Type} [Field k] {P : Ranked k → Prop}
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 400000

theorem branch_count (F : GeometricFamily k) (a : Subtype P)
    (U : F.X.Opens) (V : F.B.Opens) (le : U ≤ F.π ⁻¹ᵁ V)
    (i : R →+* S) (e : Arrow.mk (F.openImage U V le).π ≅ Arrow.mk (Spec.map (CommRingCat.ofHom i)))
    (q : Polynomial R) (m : q.Monic) (w : S) (h : q.eval₂ i w = 0) :
    let M := F.openImage U V le
    let B := M.overBranches
      (e.hom.left ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.lift i w h)))
      (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot q))) ≫ e.inv.right)
    ∀ (b c : Smaller (measure P) a),
      b.val.val.family = F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩ →
      c.val.val.family = F.overHitComplement U V →
      ∀ (d : Subtype P), d.val.family = B →
      ∀ (hr : d.val.r ≤ a.val.r) (hdim : d.val.r = a.val.r → d.val.d ≤ a.val.d)
        (p : Candidate (Subtype P)), realizedStep P d p →
      ∀ (drop : Candidate.decreases (measure P) d p = true),
      handles a F (.add (.recurse b) (.add (.cover q.natDegree
        ((Candidate.compile (measure P) d p drop).reindex (widen hr hdim))) (.recurse c))) := by
  intro M B
  intro b c hb hc d same h1 h2 p step drop
  have left := handles.recur b
  have right := handles.recur c
  rw [hb] at left
  rw [hc] at right
  have middle := (handles.search p step drop).move h1 h2
  rw [same] at middle
  exact handles.openImageCount F U V le left
    (handles.selector (F.openImage U V le) (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e)
      i e.hom.w q m w h middle) right
#print axioms branch_count
theorem affine_generic_count (f : R →+* S)
    (comm : (algebraMap S L).comp f = (algebraMap K L).comp (algebraMap R K))
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    (base : Set (Spec (CommRingCat.of R))) (total : Set (Spec (CommRingCat.of S)))
    (a : Subtype P) :
    let F := affineSource (CommRingCat.ofHom f) t base total
    ∃ (r : R) (s : S), r ≠ 0 ∧ s ≠ 0 ∧
    ∃ (hd : f r ∣ s) (i : Localization.Away r →+* Localization.Away s)
      (hi : i.comp (algebraMap R _) = (algebraMap S _).comp f)
      (q : Polynomial (Localization.Away r)) (w : Localization.Away s)
      (h : q.eval₂ i w = 0),
    let U : F.X.Opens := basicOpen s
    let V : F.B.Opens := basicOpen r
    let M := F.openImage U V (principal_le (CommRingCat.ofHom f) r s hd)
    let e := affineOpenImageIso (CommRingCat.ofHom f) t base total r s hd i hi
    let B := M.overBranches
      (e.hom.left ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.lift i w h)))
      (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away r) (AdjoinRoot q))) ≫ e.inv.right)
    letI := (AdjoinRoot.lift i w h).toAlgebra
    Algebra.Etale (Localization.Away r) (AdjoinRoot q) ∧
    q.natDegree = Module.finrank K (algebraicClosure K L) ∧
    (∃ l : AdjoinRoot q →+* algebraicClosure K L,
      letI := l.toAlgebra
      IsFractionRing (AdjoinRoot q) (algebraicClosure K L) ∧
      GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap (algebraicClosure K L)
        (Localization.Away s ⊗[AdjoinRoot q] (algebraicClosure K L)))))) ∧
    ∀ (b c : Smaller (measure P) a),
      b.val.val.family = F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩ →
      c.val.val.family = F.overHitComplement U V →
      ∀ (d : Subtype P), d.val.family = B →
      ∀ (hr : d.val.r ≤ a.val.r) (hdim : d.val.r = a.val.r → d.val.d ≤ a.val.d)
        (p : Candidate (Subtype P)), realizedStep P d p →
      ∀ (drop : Candidate.decreases (measure P) d p = true),
      handles a F (.add (.recurse b) (.add (.cover q.natDegree
        ((Candidate.compile (measure P) d p drop).reindex (widen hr hdim))) (.recurse c))) := by
  obtain ⟨z,gen,sep,r,s,hr,hs,hd,u,j,i,q,w,hu,hj,ur,_,hi,sq,hq,m,deg,et,hw,⟨h,_⟩,_⟩ :=
    primitive_square K L f comm
  letI : IsDomain (Localization.Away s) := Function.Injective.isDomain j hj
  letI := u.toAlgebra
  letI : IsDomain (Localization.Away r) := Function.Injective.isDomain u hu
  letI : IsFractionRing (Localization.Away r) K := away_fraction r u hu ur
  obtain ⟨l,_,frac,geo⟩ := branch_fiber z gen q m hq i j hj sq w hw h
  refine ⟨r,s,hr,hs,hd,i,hi,q,w,h,et,deg,⟨l,frac,geo⟩,?_⟩
  exact branch_count (affineSource (CommRingCat.ofHom f) t base total) a
    (basicOpen s) (basicOpen r) (principal_le (CommRingCat.ofHom f) r s hd)
    i (affineOpenImageIso (CommRingCat.ofHom f) t base total r s hd i hi) q m w h
#print axioms affine_generic_count
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
