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
variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
  [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
variable {k : Type} [Field k] {P : Ranked k → Prop}
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

theorem affine_drop_count [Algebra R S] [Algebra.FiniteType R S]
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
  obtain ⟨l,_,frac,geo⟩ := branch_fiber z gen q m (hq.trans hp) i j hj sq w (hw.trans wt) h
  refine ⟨r,s,hr,hs,hd,i,hi,q,w,h,fib,et,deg,⟨l,frac,geo⟩,?_⟩
  exact branch_count (affineSource (CommRingCat.ofHom (algebraMap R S)) t base total) a
    (basicOpen s) (basicOpen r) (principal_le (CommRingCat.ofHom (algebraMap R S)) r s hd)
    i (affineOpenImageIso (CommRingCat.ofHom (algebraMap R S)) t base total r s hd i hi) q m w h
#print axioms affine_drop_count
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory
variable {k : Type} [Field k]
theorem both_children (a : Ranked k) (F : GeometricFamily k)
    [IrreducibleSpace F.B] (same : a.family = F)
    (U : F.X.Opens) (V : F.B.Opens) (ne : (V : Set F.B).Nonempty)
    {d n : ℕ} (dim : topologicalKrullDim F.B ≤ d) (hd : d < a.d) (hn : n < a.r)
    (fib : ∀ b, topologicalKrullDim ↥((F.overHitComplement U V).π ⁻¹' {b}) < n) :
    ∃ b c : Smaller rank a,
      b.val.family = F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩ ∧
      c.val.family = F.overHitComplement U V ∧
      b.val.r = a.r ∧ b.val.d = d ∧ c.val.r = n ∧ c.val.d = d+1 := by
  subst F
  exact ⟨a.closedOpenChild V d hd dim ne,a.hitComplementChild a.family U V dim hn fib,
    rfl,rfl,rfl,rfl,rfl,rfl⟩
#print axioms both_children
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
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
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

theorem affine_both_count [Algebra R S] [Algebra.FiniteType R S]
    (comm : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    (base : Set (Spec (CommRingCat.of R))) (total : Set (Spec (CommRingCat.of S)))
    (a : Subtype P) (n : ℕ) (dim : ringKrullDim (S ⊗[R] K) ≤ n)
    (same : a.val.family = affineSource (CommRingCat.ofHom (algebraMap R S)) t base total)
    (D : ℕ) (baseDim : topologicalKrullDim (PrimeSpectrum R) ≤ D)
    (hD : D < a.val.d) (hn : n < a.val.r) :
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
    (∃ l : AdjoinRoot q →+* algebraicClosure K L,
      letI := l.toAlgebra
      IsFractionRing (AdjoinRoot q) (algebraicClosure K L) ∧
      GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap (algebraicClosure K L)
        (Localization.Away s ⊗[AdjoinRoot q] (algebraicClosure K L)))))) ∧
    ∃ b c : Smaller rank a.val,
      b.val.family = F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩ ∧
      c.val.family = F.overHitComplement U V ∧
      b.val.r = a.val.r ∧ b.val.d = D ∧ c.val.r = n ∧ c.val.d = D+1 ∧
      ∀ (pb : P b.val) (pc : P c.val),
      ∀ (d : Subtype P), d.val.family = B →
      ∀ (hr : d.val.r ≤ a.val.r) (hdim : d.val.r = a.val.r → d.val.d ≤ a.val.d)
        (p : Candidate (Subtype P)), realizedStep P d p →
      ∀ (drop : Candidate.decreases (measure P) d p = true),
      handles a F (.add (.recurse ⟨⟨b.val,pb⟩,b.property⟩) (.add (.cover q.natDegree
        ((Candidate.compile (measure P) d p drop).reindex (widen hr hdim))) (.recurse ⟨⟨c.val,pc⟩,c.property⟩))) := by
  intro F
  obtain ⟨r,s,hr,hs,hd,i,hi,q,w,h,fib,et,deg,geo,count⟩ :=
    affine_drop_count K L comm t base total a n dim
  have ne : (basicOpen r : Set (PrimeSpectrum R)).Nonempty :=
    ⟨⟨⊥,inferInstance⟩,hr⟩
  let : IrreducibleSpace F.B := inferInstanceAs (IrreducibleSpace (PrimeSpectrum R))
  obtain ⟨b,c,hb,hc,rb,db,rc,dc⟩ :=
    both_children a.val F same (basicOpen s) (basicOpen r) ne baseDim hD hn fib
  refine ⟨r,s,hr,hs,hd,i,hi,q,w,h,fib,et,deg,geo,b,c,hb,hc,rb,db,rc,dc,?_⟩
  intro pb pc
  exact count ⟨⟨b.val,pb⟩,b.property⟩ ⟨⟨c.val,pc⟩,c.property⟩ hb hc
#print axioms affine_both_count
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
