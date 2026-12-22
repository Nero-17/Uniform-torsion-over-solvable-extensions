import Q473Plus.Effect.FibreGeneralType
import Q473Plus.Effect.AffineLocal
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open Q473Plus.Effect.RelativeConstants
open IntermediateField CategoryTheory AlgebraicGeometry PrimeSpectrum
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
  [Algebra.EssFiniteType K L]
variable {R S : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CommRing S] [IsDomain S]
  [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
variable {k : Type} [Field k] {P : Ranked k → Prop}
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 800000

theorem affine_gt [Algebra R S] [Algebra.FiniteType R S]
    (comm : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType t]
    (base : Set (Spec (CommRingCat.of R))) (total : Set (Spec (CommRingCat.of S)))
    (a : Subtype P) (n : ℕ) (dim : ringKrullDim (S ⊗[R] K) ≤ n)
    (D : ℕ) (bd : ringKrullDim R ≤ D) (hd₀ : D < a.val.d) (hn : n < a.val.r)
    (same : a.val.family = affineSource (CommRingCat.ofHom (algebraMap R S)) t base total)
    (promise : a.val.family.FibreGeneralType) :
    let F := affineSource (CommRingCat.ofHom (algebraMap R S)) t base total
    ∃ (r : R) (s : S), r ≠ 0 ∧ s ≠ 0 ∧
    ∃ (hd : (algebraMap R S) r ∣ s) (i : Localization.Away r →+* Localization.Away s)
      (hi : i.comp (algebraMap R _) = (algebraMap S _).comp (algebraMap R S))
      (q : Polynomial (Localization.Away r)) (w : Localization.Away s)
      (h : q.eval₂ i w = 0),
    let U : F.X.Opens := basicOpen s
    let V : F.B.Opens := basicOpen r
    let M := F.openImage U V (principal_le (CommRingCat.ofHom (algebraMap R S)) r s hd)
    let e := affineOpenImageIso (CommRingCat.ofHom (algebraMap R S)) t base total r s hd i hi
    let B := M.overBranches
      (e.hom.left ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.lift i w h)))
      (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away r) (AdjoinRoot q))) ≫ e.inv.right)
    letI := (AdjoinRoot.lift i w h).toAlgebra
    (∀ b, topologicalKrullDim ↥((F.overHitComplement U V).π ⁻¹' {b}) < n) ∧
    Algebra.Etale (Localization.Away r) (AdjoinRoot q) ∧
    q.natDegree = Module.finrank K (algebraicClosure K L) ∧
    ∃ (v : Localization.Away s) (u₀ : R) (m : ℕ), v ≠ 0 ∧ u₀ ≠ 0 ∧
    Algebra.IsStandardSmoothOfRelativeDimension m (AdjoinRoot q) (Localization.Away v) ∧
    let u := algebraMap R (Localization.Away r) u₀
    let W : B.B.Opens := basicOpen (algebraMap (Localization.Away r) (AdjoinRoot q) u)
    let T : B.X.Opens := (e.hom.left ⁻¹ᵁ basicOpen v) ⊓ B.π ⁻¹ᵁ W
    ∃ (b c l r' : Smaller rank a.val) (d : Ranked k),
      b.val.family = F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩ ∧
      c.val.family = F.overHitComplement U V ∧
      l.val.family = B.closedRebase ⟨(W : Set B.B)ᶜ,W.isOpen.isClosed_compl⟩ ∧
      r'.val.family = B.overHitComplement T W ∧ d.family = B.openImage T W inf_le_right ∧
      b.val.r = a.val.r ∧ b.val.d = D ∧ c.val.r = n ∧ c.val.d = D+1 ∧
      l.val.r = a.val.r ∧ l.val.d = D ∧ r'.val.r = n ∧ r'.val.d = D+1 ∧
      ∃ (hrank : d.r = a.val.r) (hbase : d.d = a.val.d),
      GeometricallyIntegral d.family.π ∧ SmoothOfRelativeDimension m d.family.π ∧
      IsIntegral d.family.B ∧ LocallyOfFiniteType d.family.t ∧
      topologicalKrullDim d.family.B ≤ (d.d.pred : ℕ) ∧
      (∀ b, topologicalKrullDim ↥(d.family.π ⁻¹' {b}) < d.r) ∧
      0 < d.r ∧ 0 < d.d ∧
      b.val.family.FibreGeneralType ∧ c.val.family.FibreGeneralType ∧
      l.val.family.FibreGeneralType ∧ r'.val.family.FibreGeneralType ∧ d.family.FibreGeneralType ∧
      ∀ (pb : P b.val) (pc : P c.val) (pl : P l.val) (pr : P r'.val) (pd : P d),
      ∀ (p : Candidate (Subtype P)), realizedStep P ⟨d,pd⟩ p →
      ∀ (drop : Candidate.decreases (measure P) ⟨d,pd⟩ p = true),
      let middle := (Candidate.compile (measure P) ⟨d,pd⟩ p drop).reindex
        (widen (b := ⟨d,pd⟩) (a := a) hrank.le (fun _ => hbase.le))
      handles a F (.add (.recurse ⟨⟨b.val,pb⟩,b.property⟩) (.add (.cover q.natDegree
        (.add (.recurse ⟨⟨l.val,pl⟩,l.property⟩) (.add middle
          (.recurse ⟨⟨r'.val,pr⟩,r'.property⟩)))) (.recurse ⟨⟨c.val,pc⟩,c.property⟩))) := by

  obtain ⟨r,s,hr,hs,hd,i,hi,q,w,h,fib,et,deg,v,u,m,hv,hu,sm,b,c,l,r',d,
    hb,hc,hl,hr',hd',rb,db,rc,dc,rl,dl,rr,dr,rd,dd,gi,sd,ib,ft,baseDim,all,rpos,dpos,count⟩ :=
    affine_local K L comm t base total a n dim D bd hd₀ hn same
  rw [same] at promise
  let F := affineSource (CommRingCat.ofHom (algebraMap R S)) t base total
  let le := principal_le (CommRingCat.ofHom (algebraMap R S)) r s hd
  let M := F.openImage (basicOpen s) (basicOpen r) le
  let e := affineOpenImageIso (CommRingCat.ofHom (algebraMap R S)) t base total r s hd i hi
  let Q := e.hom.left ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.lift i w h))
  let J := Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away r) (AdjoinRoot q))) ≫ e.inv.right
  have eq : Q ≫ J = M.π := by
    unfold Q J
    rw [Category.assoc,← Spec.map_comp_assoc]
    have comp : CommRingCat.ofHom (algebraMap (Localization.Away r) (AdjoinRoot q)) ≫
        CommRingCat.ofHom (AdjoinRoot.lift i w h) = CommRingCat.ofHom i := by
      ext x
      exact DFunLike.congr_fun (AdjoinRoot.lift_comp_of h) x
    have he : e.hom.left ≫ Spec.map (CommRingCat.ofHom i) = M.π ≫ e.hom.right := e.hom.w
    have re : e.hom.right ≫ e.inv.right = 𝟙 M.B := (Arrow.rightFunc.mapIso e).hom_inv_id
    rw [comp,← Category.assoc,he,Category.assoc,re,Category.comp_id]
  have gm : M.FibreGeneralType := promise.openImage _ _ le
  have gb : (M.overBranches Q J).FibreGeneralType := gm.branches Q J eq
  refine ⟨r,s,hr,hs,hd,i,hi,q,w,h,fib,et,deg,v,u,m,hv,hu,sm,b,c,l,r',d,
    hb,hc,hl,hr',hd',rb,db,rc,dc,rl,dl,rr,dr,rd,dd,gi,sd,ib,ft,baseDim,all,rpos,dpos,
    ?_,?_,?_,?_,?_,count⟩
  · rw [hb]; exact promise.closedRebase _
  · rw [hc]; exact promise.hit _ _
  · rw [hl]; exact gb.closedRebase _
  · rw [hr']; exact gb.hit _ _
  · rw [hd']; exact gb.openImage _ _ _
#print axioms affine_gt
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
