import Q473Plus.Effect.DoubleChartCount
import Q473Plus.Effect.LiftGeneric
import Q473Plus.Effect.RestrictedViaIso
import Q473Plus.Effect.RootBaseDimension
import Q473Plus.Effect.OpenAwayGI
import Q473Plus.Effect.AffineBothCount
import Q473Plus.Effect.AdjoinLiftFinite
import Q473Plus.Effect.BranchChart
import Q473Plus.Effect.ShrinkSquare
import Q473Plus.Effect.AffineDrop
import Q473Plus.Effect.AffineGenericCount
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
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 800000

theorem affine_nested [Algebra R S] [Algebra.FiniteType R S]
    (comm : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    (base : Set (Spec (CommRingCat.of R))) (total : Set (Spec (CommRingCat.of S)))
    (a : Subtype P) (n : ℕ) (dim : ringKrullDim (S ⊗[R] K) ≤ n) :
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
    GeometricallyIntegral ((Scheme.Opens.ι (X := Spec (CommRingCat.of (Localization.Away s))) (basicOpen v) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (AdjoinRoot q) (Localization.Away s)))) ∣_ W) ∧
    (∀ b, topologicalKrullDim ↥((B.overHitComplement T W).π ⁻¹' {b}) < n) ∧
    topologicalKrullDim B.B ≤ ringKrullDim R ∧
    ∀ (b c l r : Smaller (measure P) a),
      b.val.val.family = F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩ →
      c.val.val.family = F.overHitComplement U V →
      l.val.val.family = B.closedRebase ⟨(W : Set B.B)ᶜ,W.isOpen.isClosed_compl⟩ →
      r.val.val.family = B.overHitComplement T W →
      ∀ (d : Subtype P), d.val.family = B.openImage T W inf_le_right →
      ∀ (hr : d.val.r ≤ a.val.r) (hdim : d.val.r = a.val.r → d.val.d ≤ a.val.d)
        (p : Candidate (Subtype P)), realizedStep P d p →
      ∀ (drop : Candidate.decreases (measure P) d p = true),
      handles a F (.add (.recurse b) (.add (.cover q.natDegree
        (.add (.recurse l) (.add
          ((Candidate.compile (measure P) d p drop).reindex (widen hr hdim))
          (.recurse r)))) (.recurse c))) := by
  let f := algebraMap R S
  have inj : Function.Injective (algebraMap R S) := by
    apply Function.Injective.of_comp (f := algebraMap S L)
    change Function.Injective ((algebraMap S L).comp (algebraMap R S))
    rw [comm]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  obtain ⟨_,z,gen,sep,_⟩ := primitive_geometry K L
  have root : (minpoly K z).eval₂ (algebraMap K L) z.val = 0 := by
    rw [← Polynomial.aeval_def]
    change Polynomial.aeval ((algebraicClosure K L).val z) _ = _
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨x,y,hx,hy,dvd,v,k',_,p,t',_,_,vx,ky,_,_,hp,mp,np,se,wt,_⟩ :=
    spread_square f (algebraMap K L) comm (minpoly K z) (minpoly.monic sep.isIntegral) z.val root
  obtain ⟨b,hb,fib⟩ := affine_drop K inj y hy x dvd t base total n dim
  obtain ⟨hr,hs,hd,u,j,i,q,w,hu,hj,ur,_,hi,sq,hq,m,nq,sp,hw,⟨h,_⟩⟩ :=
    shrink_square f (algebraMap K L) comm hx hy dvd vx ky mp (se sep)
      (w := t') (by rw [hp,wt,root]) b hb
  let r := x*b
  let s := y*f b
  have et := adjoinRoot_etale q m sp
  have deg := nq.trans (np.trans (primitive_degree gen sep))
  letI : IsDomain (Localization.Away s) := Function.Injective.isDomain j hj
  letI := u.toAlgebra
  letI : IsDomain (Localization.Away r) := Function.Injective.isDomain u hu
  letI : IsFractionRing (Localization.Away r) K := away_fraction r u hu ur
  obtain ⟨l,_,frac,v,b₀,d₀,hv,hb₀,sm,gi⟩ := branch_chart z gen q m (hq.trans hp) i j hj sq w (hw.trans wt) h
    (adjoin_lift_finite r s q i hi w h)
  obtain ⟨u₀,hu₀,du⟩ := descend_branch_nonzero (T := Localization.Away r) r b₀ hb₀
  have geo : ∀ (E : Type) [Field E] [Algebra (AdjoinRoot q) E],
      algebraMap (AdjoinRoot q) E (algebraMap (Localization.Away r) (AdjoinRoot q)
        (algebraMap R (Localization.Away r) u₀)) ≠ 0 →
      algebraMap (AdjoinRoot q) E (algebraMap (Localization.Away r) (AdjoinRoot q) b₀) ≠ 0 := by
    intro E _ _ he hh
    apply he
    exact zero_dvd_iff.mp (hh ▸ map_dvd (algebraMap (AdjoinRoot q) E)
      (map_dvd (algebraMap (Localization.Away r) (AdjoinRoot q)) du))
  letI := l.toAlgebra
  have : IsFractionRing (AdjoinRoot q) (algebraicClosure K L) := frac
  letI := (AdjoinRoot.lift i w h).toAlgebra
  have bound := (lift_generic_dim inj r s hs q i hi w h K (algebraicClosure K L)).trans dim
  let F := affineSource (CommRingCat.ofHom (algebraMap R S)) t base total
  let le := principal_le (CommRingCat.ofHom (algebraMap R S)) r s hd
  let e := affineOpenImageIso (CommRingCat.ofHom (algebraMap R S)) t base total r s hd i hi
  let M := F.openImage (basicOpen s) (basicOpen r) le
  let a₀ := algebraMap (Localization.Away r) (AdjoinRoot q) (algebraMap R (Localization.Away r) u₀)
  refine ⟨r,s,hr,hs,hd,i,hi,q,w,h,fib,et,deg,v,u₀,d₀,hv,hu₀,sm,?_,?_,adjoinRoot_spec_dim_le r q m,?_⟩
  · exact Q473Plus.Dominance.sourceOpenGI_of_tensor a₀ v (fun E _ _ he => (gi E (geo E he)).1)
  · exact branch_hit_dim M (Arrow.leftFunc.mapIso e)
      (e.hom.left ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.lift i w h)))
      (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away r) (AdjoinRoot q))) ≫ e.inv.right)
      rfl a₀ v (n := n) (restricted_from_field a₀ v (n := n)
        (fun E _ _ he => lt_of_lt_of_le (gi E (geo E he)).2 bound))
  · exact double_chart_count F a (basicOpen s) (basicOpen r) le i e q m w h v
      (algebraMap R (Localization.Away r) u₀)
#print axioms affine_nested
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
