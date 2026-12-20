import AtlasSecondFork
import Q473Plus.Effect.AffineDropBoth
import Q473Plus.Effect.FieldFibreTransfer
import Q473Plus.Effect.SameRankAtlas
import Q473Plus.Effect.BranchFiniteType
import Q473Plus.Effect.RankedChartFamily
import Q473Plus.Effect.ChartRanks
import Q473Plus.Effect.ChartFactor
import Q473Plus.Effect.ImageAwayGI
import Q473Plus.Effect.ImageAwaySmooth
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
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 800000

theorem atlas_affine_local [Algebra R S] [Algebra.FiniteType R S]
    (comm : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType t]
    (base : Set (Spec (CommRingCat.of R))) (total : Set (Spec (CommRingCat.of S)))
    (a : Subtype P) (n : ℕ) (dim : ringKrullDim (S ⊗[R] K) ≤ n)
    (D : ℕ) (bd : ringKrullDim R ≤ D) (hd₀ : D < a.val.d) (hn : n < a.val.r)
    (ha : AtlasLocal a.val)
    (whole : ∀ b, topologicalKrullDim ↥(a.val.family.π ⁻¹' {b}) < a.val.r)
    (same : a.val.family = affineSource (CommRingCat.ofHom (algebraMap R S)) t base total) :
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
      AtlasLocal b.val ∧ AtlasLocal c.val ∧ AtlasLocal l.val ∧ AtlasLocal r'.val ∧ AtlasLocal d ∧
      ∀ (pb : P b.val) (pc : P c.val) (pl : P l.val) (pr : P r'.val) (pd : P d),
      ∀ (p : Candidate (Subtype P)), realizedStep P ⟨d,pd⟩ p →
      ∀ (drop : Candidate.decreases (measure P) ⟨d,pd⟩ p = true),
      let middle := (Candidate.compile (measure P) ⟨d,pd⟩ p drop).reindex
        (widen (b := ⟨d,pd⟩) (a := a) hrank.le (fun _ => hbase.le))
      handles a F (.add (.recurse ⟨⟨b.val,pb⟩,b.property⟩) (.add (.cover q.natDegree
        (.add (.recurse ⟨⟨l.val,pl⟩,l.property⟩) (.add middle
          (.recurse ⟨⟨r'.val,pr⟩,r'.property⟩)))) (.recurse ⟨⟨c.val,pc⟩,c.property⟩))) := by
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
  obtain ⟨b,hb,fib,opened⟩ := affine_drop_both K inj y hy x dvd t base total n dim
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
  let Q := e.hom.left ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.lift i w h))
  let J := Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away r) (AdjoinRoot q))) ≫ e.inv.right
  let B := M.overBranches Q J
  let W : B.B.Opens := basicOpen a₀
  let T : B.X.Opens := (e.hom.left ⁻¹ᵁ basicOpen v) ⊓ B.π ⁻¹ᵁ W
  have ne : (basicOpen r : Set (PrimeSpectrum R)).Nonempty := ⟨⟨⊥,inferInstance⟩,hr⟩
  letI : IrreducibleSpace F.B := inferInstanceAs (IrreducibleSpace (PrimeSpectrum R))
  have baseDim : topologicalKrullDim F.B ≤ D :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).le.trans bd
  obtain ⟨b',c,hb',hc,rb,db,rc,dc⟩ :=
    both_children a.val F same (basicOpen s) (basicOpen r) ne baseDim hd₀ hn fib
  have : IsDomain (AdjoinRoot q) := Function.Injective.isDomain l
    (IsFractionRing.injective (AdjoinRoot q) (algebraicClosure K L))
  letI : IrreducibleSpace B.B := inferInstanceAs (IrreducibleSpace (PrimeSpectrum (AdjoinRoot q)))
  have a₀ne : a₀ ≠ 0 := by
    intro he
    have hw := congrArg (AdjoinRoot.lift i w h) he
    rw [map_zero] at hw
    have hu' := DFunLike.congr_fun (AdjoinRoot.lift_comp_of h) (algebraMap R (Localization.Away r) u₀)
    have hh := DFunLike.congr_fun hi u₀
    have heq : algebraMap S (Localization.Away s) (algebraMap R S u₀) = 0 :=
      hh.symm.trans (hu'.symm.trans hw)
    exact hu₀ (inj ((IsLocalization.injective (Localization.Away s)
      (show Submonoid.powers s ≤ nonZeroDivisors S from powers_le_nonZeroDivisors_of_noZeroDivisors hs))
      (heq.trans (map_zero _).symm) |>.trans (map_zero _).symm))
  have nw : (W : Set B.B).Nonempty := ⟨⟨⊥,inferInstance⟩,a₀ne⟩
  have all := chart_factor M (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e)
    i e.hom.w q w h (fun b' => lt_of_le_of_lt (opened le b') (Nat.cast_lt.mpr hn))
  have res := branch_hit_dim M (Arrow.leftFunc.mapIso e) Q J rfl a₀ v (n := n)
    (restricted_from_field a₀ v (n := n) (fun E _ _ he => lt_of_lt_of_le (gi E (geo E he)).2 bound))
  obtain ⟨l',r',d,hl,hr',hd',rl,dl,rr,dr,rd,dd⟩ := chart_ranks a.val B T W inf_le_right nw
    ((adjoinRoot_spec_dim_le r q m).trans bd) hd₀ hn all res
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
  have fq : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (AdjoinRoot.lift i w h))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr (adjoin_lift_finite r s q i hi w h)
  have fi : LocallyOfFiniteType e.hom.left :=
    inferInstanceAs (LocallyOfFiniteType (Arrow.leftFunc.mapIso e).hom)
  have qt : LocallyOfFiniteType Q := by unfold Q; infer_instance
  have tf : LocallyOfFiniteType F.t := inferInstanceAs (LocallyOfFiniteType t)
  obtain ⟨ab,ac⟩ := atlasLocalFork ha F same (basicOpen s) (basicOpen r) ne baseDim hb' hc db dc
  rw [same] at whole
  obtain ⟨al,ar,ad⟩ := @atlasSecondFork k _ a.val l'.val r'.val d ha F same
    (basicOpen s) (basicOpen r) le (Spec (CommRingCat.of (AdjoinRoot q))) _
    (inferInstanceAs (IrreducibleSpace B.B)) Q J eq qt
    (branch_finite_type F (basicOpen s) (basicOpen r) le (Arrow.rightFunc.mapIso e) q).1
    D ((adjoinRoot_spec_dim_le r q m).trans bd) hd₀ whole T W inf_le_right nw hl hr' hd' dl dr dd
  refine ⟨r,s,hr,hs,hd,i,hi,q,w,h,fib,et,deg,v,u₀,d₀,hv,hu₀,sm,b',c,l',r',d,
    hb',hc,hl,hr',hd',rb,db,rc,dc,rl,dl,rr,dr,rd,dd,?_,?_,?_,?_,?_,?_,?_,?_,ab,ac,al,ar,ad,?_⟩
  · rw [hd']
    exact Q473Plus.Dominance.imageOpenGI_of_tensor (Arrow.leftFunc.mapIso e) Q rfl a₀ v
      (fun E _ _ he => (gi E (geo E he)).1)
  · rw [hd']
    exact Q473Plus.Dominance.imageOpenSmooth_of_standard (Arrow.leftFunc.mapIso e) Q rfl a₀ v d₀ sm
  · rw [hd']
    letI : IsIntegral B.B := inferInstanceAs (IsIntegral (Spec (CommRingCat.of (AdjoinRoot q))))
    have neW : Nonempty W.toScheme := Set.nonempty_coe_sort.mpr nw
    exact inferInstanceAs (IsIntegral W.toScheme)
  · rw [hd']
    letI : LocallyOfFiniteType F.t := inferInstanceAs (LocallyOfFiniteType t)
    exact (branch_finite_type F (basicOpen s) (basicOpen r) le (Arrow.rightFunc.mapIso e) q).2 W
  · rw [hd',dd]
    exact (topologicalKrullDim_subspace_le _ (W : Set B.B)).trans
      (((adjoinRoot_spec_dim_le r q m).trans bd).trans (Nat.cast_le.mpr (show D ≤ a.val.d.pred from Nat.le_pred_of_lt hd₀)))
  · rw [hd',rd]
    exact B.openImage_fibre_dim T W inf_le_right all
  · omega
  · omega
  · intro pb pc pl pr pd candidate step drop
    exact double_chart_count F a (basicOpen s) (basicOpen r) le i e q m w h v
      (algebraMap R (Localization.Away r) u₀) ⟨⟨b'.val,pb⟩,b'.property⟩ ⟨⟨c.val,pc⟩,c.property⟩
      ⟨⟨l'.val,pl⟩,l'.property⟩ ⟨⟨r'.val,pr⟩,r'.property⟩ hb' hc hl hr' ⟨d,pd⟩ hd'
      rd.le (fun _ => dd.le) candidate step drop
#print axioms atlas_affine_local
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

