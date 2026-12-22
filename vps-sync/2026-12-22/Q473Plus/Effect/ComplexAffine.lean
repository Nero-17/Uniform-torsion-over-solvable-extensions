import Q473Plus.Effect.ComplexCut
import Q473Plus.Effect.AffinePromised
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {k : Type} [Field k] (F : GeometricFamily k)

variable {F} {G : GeometricFamily k} {E : Type} [Field E]
theorem FibreAt.cartesian (prop : F.FibreAt E)
    (i : G.X ⟶ F.X) (u : G.B ⟶ F.B) (sq : IsPullback i G.π F.π u) :
    G.FibreAt E :=
  prop.restrict i u sq.w (relative_immersion_pullback sq)

theorem FibreAt.immersion (prop : F.FibreAt E)
    (i : G.X ⟶ F.X) (hi : IsImmersion i) (u : G.B ⟶ F.B) (eq : i ≫ F.π = G.π ≫ u) :
    G.FibreAt E := by
  apply prop.restrict i u eq
  have : IsImmersion (pullback.lift i G.π eq ≫ pullback.fst F.π u) := by
    rw [pullback.lift_fst]
    infer_instance
  exact IsImmersion.of_comp _ (pullback.fst F.π u)

theorem FibreAt.powers (prop : F.FibreAt E) (T : Tower F)
    (V : ∀ i, Set ↥(T.W i)) (i : ℕ) : (T.fibrePart V i).FibreAt E :=
  prop.cartesian (T.j i) (T.q i) (T.cart i).flip

theorem FibreAt.openImage (prop : F.FibreAt E)
    (U : F.X.Opens) (V : F.B.Opens) (e : U ≤ F.π ⁻¹ᵁ V) :
    (F.openImage U V e).FibreAt E :=
  prop.immersion (G := F.openImage U V e) U.ι (inferInstanceAs (IsImmersion U.ι)) V.ι (Scheme.Hom.resLE_comp_ι F.π e).symm

theorem FibreAt.branches (prop : F.FibreAt E) {T : Scheme.{0}}
    (q : F.X ⟶ T) (r : T ⟶ F.B) (eq : q ≫ r = F.π) :
    (F.overBranches q r).FibreAt E :=
  prop.immersion (G := F.overBranches q r) (𝟙 F.X) (inferInstanceAs (IsImmersion (𝟙 F.X))) r ((Category.id_comp F.π).trans eq.symm)

theorem FibreAt.closedRebase (prop : F.FibreAt E)
    (S : TopologicalSpace.Closeds F.B) : (F.closedRebase S).FibreAt E :=
  prop.cartesian (pullback.snd _ F.π) _ (IsPullback.of_hasPullback _ F.π).flip
theorem FibreAt.closedOverOpen (prop : F.FibreAt E)
    (op : IsOpen F.base) (cl : IsClosed F.total) :
    (F.closedOverOpen op cl).FibreAt E := by
  let i := (F.totalIdeal cl).subschemeι
  let u := (F.openBase op).ι
  let j := pullback.snd u (i ≫ F.π) ≫ i
  have hj : IsImmersion j := by unfold j i u; infer_instance
  have eq : j ≫ F.π = pullback.fst u (i ≫ F.π) ≫ u := by
    unfold j; rw [Category.assoc, ← pullback.condition]
  intro b
  exact FibreAt.immersion (F := F) (G := F.closedOverOpen op cl) prop j hj u eq (E := E) b

theorem FibreAt.hit (prop : F.FibreAt E)
    (U : F.X.Opens) (V : F.B.Opens) : (F.overHitComplement U V).FibreAt E :=
  FibreAt.closedOverOpen
    (F := {F with base := (V : Set F.B), total := (U : Set F.X)ᶜ}) prop
    V.isOpen U.isOpen.isClosed_compl
#print axioms FibreAt.hit
#print axioms FibreAt.restrict
#print axioms FibreAt.powers
end Q473Plus.Effect.Payload.GeometricFamily

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}
theorem Stage.branchComplex (s : Stage a n) (h : s.Valid)
    (prop : a.family.FibreAt ℂ) (j : Option (Fin n)) :
    (s.realizedBranch h j).val.family.FibreAt ℂ := by
  cases j with
  | none =>
    let := h.irrBase
    change (a.family.closedRebase (a.residualBase s.V (h.op 0 (Nat.zero_le n)).1)).FibreAt ℂ
    exact prop.closedRebase (a.residualBase s.V (h.op 0 (Nat.zero_le n)).1)
  | some i =>
    have hp : (a.family.powers.fibrePart s.V i.val).FibreAt ℂ := by
      intro c
      exact prop.powers a.family.powers s.V i.val (E := ℂ) c
    change ((a.family.powers.fibrePart s.V i.val).closedOverOpen (h.op i.val i.isLt.le).1
      (h.op _ i.isLt).1.isClosed_compl).FibreAt ℂ
    exact hp.closedOverOpen (h.op i.val i.isLt.le).1
      (h.op _ i.isLt).1.isClosed_compl
#print axioms Stage.branchComplex
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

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

theorem affine_complex [Algebra R S] [Algebra.FiniteType R S]
    (comm : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType t]
    (base : Set (Spec (CommRingCat.of R))) (total : Set (Spec (CommRingCat.of S)))
    (a : Subtype P) (n : ℕ) (dim : ringKrullDim (S ⊗[R] K) ≤ n)
    (D : ℕ) (bd : ringKrullDim R ≤ D) (hd₀ : D < a.val.d) (hn : n < a.val.r)
    (same : a.val.family = affineSource (CommRingCat.ofHom (algebraMap R S)) t base total)
    (promise : a.val.family.FibreAt ℂ) :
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
      b.val.family.FibreAt ℂ ∧ c.val.family.FibreAt ℂ ∧
      l.val.family.FibreAt ℂ ∧ r'.val.family.FibreAt ℂ ∧ d.family.FibreAt ℂ ∧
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
  have gm : M.FibreAt ℂ := promise.openImage _ _ le
  have gb : (M.overBranches Q J).FibreAt ℂ := gm.branches Q J eq
  refine ⟨r,s,hr,hs,hd,i,hi,q,w,h,fib,et,deg,v,u,m,hv,hu,sm,b,c,l,r',d,
    hb,hc,hl,hr',hd',rb,db,rc,dc,rl,dl,rr,dr,rd,dd,gi,sd,ib,ft,baseDim,all,rpos,dpos,
    ?_,?_,?_,?_,?_,count⟩
  · rw [hb]; exact promise.closedRebase _
  · rw [hc]; exact promise.hit _ _
  · rw [hl]; exact gb.closedRebase _
  · rw [hr']; exact gb.hit _ _
  · rw [hd']; exact gb.openImage _ _ _
#print axioms affine_complex
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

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


open ChildTags CategoryTheory.Limits
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

def ComplexPromised (a : Ranked k) : Prop := a.family.FibreAt ℂ

def ComplexPromisedStep (a : Subtype (@ComplexPromised k _)) : Prop :=
  ∃ p : Strata (Smaller (measure ComplexPromised) a), handles a a.val.family p

theorem affine_complex_promised [Encodable k] [DecidableEq k] [Algebra R S] [Algebra.FiniteType R S]
    (comm : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType t]
    (base : Set (Spec (CommRingCat.of R))) (total : Set (Spec (CommRingCat.of S)))
    (a : Ranked k) (n : ℕ) (dim : ringKrullDim (S ⊗[R] K) ≤ n)
    (D : ℕ) (bd : ringKrullDim R ≤ D) (hd₀ : D < a.d) (hn : n < a.r)
    (same : a.family = affineSource (CommRingCat.ofHom (algebraMap R S)) t base total) (ha : ComplexPromised a) :

    ∃ (d : Ranked k) (m : ℕ), d.r = a.r ∧ d.d = a.d ∧
      GeometricallyIntegral d.family.π ∧ SmoothOfRelativeDimension m d.family.π ∧
      ComplexPromised d ∧ IsIntegral d.family.B ∧ LocallyOfFiniteType d.family.t ∧
      (m = 0 → ComplexPromisedStep ⟨a,ha⟩) ∧
      ∀ j, ∃ C : SeedAtlas d j, C.chart ≫ (d.family.powers.q j ≫ d.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap k C.R)) ∧
      ∀ {E I : Type} [Field E] [NumberField E] [Fintype I]
    (f : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of k))
    {Y T : Scheme.{0}} [IsIntegral T]
    (j : Y ⟶ pullback (d.family.powers.q j ≫ d.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of E))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) (solvers : primeSolverReference)
    (citations : SchemeCitations) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim T = dim)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim) (ext : NormalizedExtension), ComplexPromisedStep ⟨a,ha⟩ := by
  let P := @ComplexPromised k _
  obtain ⟨r,s,hr,hs,hd,i,hi,q,w,h,fib,et,deg,v,u,m,hv,hu,sm,b,c,l,r',d,
    hb,hc,hl,hr',hd',rb,db,rc,dc,rl,dl,rr,dr,rd,dd,gi,sd,ib,ft,baseDim,all,rpos,dpos,gb,gc,gl,gr,gd,count⟩ :=
    affine_complex K L comm t base total (P := P) ⟨a,ha⟩ n dim D bd hd₀ hn same ha
  have smooth : Smooth d.family.π := sd.smooth
  have assemble (p : Candidate (Subtype P)) (step : realizedStep P ⟨d,gd⟩ p)
      (drop : Candidate.decreases (measure P) ⟨d,gd⟩ p = true) : ComplexPromisedStep ⟨a,ha⟩ := by
    have hc' := count gb gc gl gr gd p step drop
    rw [← same] at hc'
    exact ⟨_,hc'⟩
  refine ⟨d,m,rd,dd,gi,sd,gd,ib,ft,?_,?_⟩
  · intro zero
    subst m
    exact assemble (.terminal 1) (realized_zero_one d) rfl
  · intro j
    obtain ⟨C,e⟩ := sameRankAtlas d rpos dpos baseDim all
      (fun f _ => fieldFibreBound_of_topological f) j
    refine ⟨C,e,?_⟩
    intro E I _ _ _ f Y T _ incl _ p _ t' compat g _ _ _ empty solvers citations dim' hd' dimension general ext
    obtain ⟨i,ok,val,step,drop⟩ :=
      target_stage d j C f incl p t' compat g empty solvers citations hd' dimension general ext
    let stage := seedStage d j C.D C.chart C.x i
    let child : Option (Fin j) → Subtype P := fun z =>
      ⟨(stage.realizedBranch val z).val,stage.branchComplex val gd z⟩
    apply assemble (.projection j (child none) (fun z => child (some z)))
    · exact step
    · simp only [Candidate.decreases,Bool.and_eq_true_iff,decide_eq_true_eq]
      exact ⟨Candidate.drops_complete (measure P) (stage.realizedBranch val none).property,
        fun z => Candidate.drops_complete (measure P) (stage.realizedBranch val (some z)).property⟩
#print axioms affine_complex_promised
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
