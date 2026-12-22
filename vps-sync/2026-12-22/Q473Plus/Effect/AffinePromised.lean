import Q473Plus.Effect.AffineGT
import Q473Plus.Effect.BranchGeneralType
import Q473Plus.Effect.AffineLocal
import Q473Plus.Effect.TargetStage
import Q473Plus.Effect.ZeroTerminal
import Q473Plus.Effect.LocalTree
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

def Promised (a : Ranked k) : Prop := a.family.FibreGeneralType

def PromisedStep (a : Subtype (@Promised k _)) : Prop :=
  ∃ p : Strata (Smaller (measure Promised) a), handles a a.val.family p

theorem affine_promised [Encodable k] [DecidableEq k] [Algebra R S] [Algebra.FiniteType R S]
    (comm : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType t]
    (base : Set (Spec (CommRingCat.of R))) (total : Set (Spec (CommRingCat.of S)))
    (a : Ranked k) (n : ℕ) (dim : ringKrullDim (S ⊗[R] K) ≤ n)
    (D : ℕ) (bd : ringKrullDim R ≤ D) (hd₀ : D < a.d) (hn : n < a.r)
    (same : a.family = affineSource (CommRingCat.ofHom (algebraMap R S)) t base total) (ha : Promised a) :

    ∃ (d : Ranked k) (m : ℕ), d.r = a.r ∧ d.d = a.d ∧
      GeometricallyIntegral d.family.π ∧ SmoothOfRelativeDimension m d.family.π ∧
      Promised d ∧ IsIntegral d.family.B ∧ LocallyOfFiniteType d.family.t ∧
      (m = 0 → PromisedStep ⟨a,ha⟩) ∧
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
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim) (ext : NormalizedExtension), PromisedStep ⟨a,ha⟩ := by
  let P := @Promised k _
  obtain ⟨r,s,hr,hs,hd,i,hi,q,w,h,fib,et,deg,v,u,m,hv,hu,sm,b,c,l,r',d,
    hb,hc,hl,hr',hd',rb,db,rc,dc,rl,dl,rr,dr,rd,dd,gi,sd,ib,ft,baseDim,all,rpos,dpos,gb,gc,gl,gr,gd,count⟩ :=
    affine_gt K L comm t base total (P := P) ⟨a,ha⟩ n dim D bd hd₀ hn same ha
  have smooth : Smooth d.family.π := sd.smooth
  have assemble (p : Candidate (Subtype P)) (step : realizedStep P ⟨d,gd⟩ p)
      (drop : Candidate.decreases (measure P) ⟨d,gd⟩ p = true) : PromisedStep ⟨a,ha⟩ := by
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
      ⟨(stage.realizedBranch val z).val,stage.branchGeneralType val gd z⟩
    apply assemble (.projection j (child none) (fun z => child (some z)))
    · exact step
    · simp only [Candidate.decreases,Bool.and_eq_true_iff,decide_eq_true_eq]
      exact ⟨Candidate.drops_complete (measure P) (stage.realizedBranch val none).property,
        fun z => Candidate.drops_complete (measure P) (stage.realizedBranch val (some z)).property⟩
#print axioms affine_promised
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
