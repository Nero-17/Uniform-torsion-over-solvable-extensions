import AtlasAffineLocal
import AtlasPowerChildren
import AtlasAffinePower
import AtlasOpenCover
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

private theorem atlasJoinSupport {A B : Type*} (f : A → B) (p : Strata A) :
    Machine.support (p.reindex f) = (Machine.support p).map f := by
  induction p with
  | finite => rfl
  | recurse => rfl
  | add p q h k => simp only [Strata.reindex,Machine.support,h,k,List.map_append]
  | cover d p h => exact h
  | power n b g => simp [Strata.reindex,Machine.support,List.map_ofFn,Function.comp_def]

theorem atlasJoinLocal {a : Ranked k} (ha : AtlasLocal a)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    (p : Strata (Smaller (measure AtlasLocal) ⟨a,ha⟩)) (hp : handles ⟨a,ha⟩ a.family p) :
    ∃ m, Tree a m := by
  let f : Smaller (measure AtlasLocal) ⟨a,ha⟩ →
      Smaller (measure (fun _ : Ranked k => True)) ⟨a,trivial⟩ := fun c =>
    ⟨⟨c.val.val,trivial⟩,c.property⟩
  apply Tree.join a (p.reindex f)
  · intro n occ
    exact (hp n occ).reindex f _ (fun _ _ h => h)
  · intro c hc
    rw [atlasJoinSupport,List.mem_map] at hc
    obtain ⟨d,_,rfl⟩ := hc
    exact ih ⟨d.val.val,d.property⟩ d.val.property

theorem atlasLocalPower [Encodable k] [DecidableEq k] [Algebra R S] [Algebra.FiniteType R S]
    (comm : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType t]
    (base : Set (Spec (CommRingCat.of R))) (total : Set (Spec (CommRingCat.of S)))
    (a : Ranked k) (n : ℕ) (dim : ringKrullDim (S ⊗[R] K) ≤ n)
    (D : ℕ) (bd : ringKrullDim R ≤ D) (hd₀ : D < a.d) (hn : n < a.r)
    (same : a.family = affineSource (CommRingCat.ofHom (algebraMap R S)) t base total) (ha : AtlasLocal a)
    (whole : ∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked k) (m : ℕ), d.r = a.r → d.d = a.d →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → AtlasPowerMap d) : ∃ m, Tree a m := by
  let P := @AtlasLocal k _
  obtain ⟨r,s,hr,hs,hd,i,hi,q,w,h,fib,et,deg,v,u,m,hv,hu,sm,b,c,l,r',d,
    hb,hc,hl,hr',hd',rb,db,rc,dc,rl,dl,rr,dr,rd,dd,gi,sd,ib,ft,baseDim,all,rpos,dpos,gb,gc,gl,gr,gd,count⟩ :=
    atlas_affine_local K L comm t base total (P := P) ⟨a,ha⟩ n dim D bd hd₀ hn ha whole same
  have smooth : Smooth d.family.π := sd.smooth
  have assemble (p : Candidate (Subtype P)) (step : realizedStep P ⟨d,gd⟩ p)
      (drop : Candidate.decreases (measure P) ⟨d,gd⟩ p = true) : ∃ m, Tree a m := by
    have hc' := count gb gc gl gr gd p step drop
    rw [← same] at hc'
    exact atlasJoinLocal ha ih _ hc'
  by_cases hm : m = 0
  · subst m
    exact assemble (.terminal 1) (realized_zero_one d) rfl
  cases model d m rd dd gi sd gd.good ib ft (Nat.pos_of_ne_zero hm) with
  | model j f incl p t' compat g empty pos dimension general =>
    obtain ⟨C,e⟩ := sameRankAtlas d rpos dpos baseDim all
      (fun f _ => fieldFibreBound_of_topological f) j
    obtain ⟨i,ok,val,step,drop⟩ :=
      target_stage d j C f incl p t' compat g empty solvers citations pos dimension general ext
    let stage := seedStage d j C.D C.chart C.x i
    have localChild (z : Option (Fin j)) : AtlasLocal (stage.realizedBranch val z).val := by
      cases z with
      | none => exact Stage.atlasBase gd stage val
      | some z => exact Stage.atlasPower gd stage val z
    let child : Option (Fin j) → Subtype P := fun z =>
      ⟨(stage.realizedBranch val z).val,localChild z⟩
    apply assemble (.projection j (child none) (fun z => child (some z)))
    · exact step
    · simp only [Candidate.decreases,Bool.and_eq_true_iff,decide_eq_true_eq]
      exact ⟨Candidate.drops_complete (measure P) (stage.realizedBranch val none).property,
        fun z => Candidate.drops_complete (measure P) (stage.realizedBranch val (some z)).property⟩
#print axioms atlasLocalPower
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
