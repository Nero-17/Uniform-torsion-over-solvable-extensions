import CommonSmoothOpen
import SearchBaseGI
import SearchOpenTransfer
import AtlasSourceEmptyCount
import AtlasSourceEmpty
import CommonHitCount
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open Q473Plus.Effect.RelativeConstants
open IntermediateField CategoryTheory AlgebraicGeometry PrimeSpectrum
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
  [Algebra.EssFiniteType K L]
variable {R S : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CommRing S] [IsDomain S]
  [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
variable {k : Type} [Field k] [CharZero k] {P : Ranked k → Prop}
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 800000


open ChildTags CategoryTheory.Limits
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

attribute [local instance] Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.ringR Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.alg
theorem atlasLocalPowerSmoothSeed [Encodable k] [DecidableEq k] [Algebra R S] [Algebra.FiniteType R S]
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
      Smooth d.family.t → GeometricallyIntegral d.family.t → 0 < m → (∃ b, d.family.valid b) →
      (∀ j, ∃ C : ChildTags.SeedAtlas d j, C.chart ≫ (d.family.powers.q j ≫ d.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap k C.R))) → AtlasPowerMap d) : ∃ m, Tree a m := by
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
  have recur (z : Ranked k) (rz : z.r = a.r) (dz : z.d = a.d) :
      ∀ c : Smaller rank z, AtlasLocal c.val → ∃ m, Tree c.val m := by
    intro c hc
    have h := c.property
    change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (z.r,z.d) at h
    rw [rz,dz] at h
    exact ih ⟨c.val,h⟩ hc
  suffices ht : ∃ n, Tree d n by
    obtain ⟨n,tree⟩ := ht
    exact assemble (.terminal n) (.inr (.inr tree.sound)) rfl
  apply smoothBaseTree d gd baseDim (Nat.pred_lt dpos.ne') (recur d rd dd)
  intro V nv aff z eq rz dz gz stz
  have transfer := openTransfer d V gi sd all
  rw [← eq,← rz] at transfer
  obtain ⟨giz,sdz,allz⟩ := transfer
  have iz : IsIntegral z.family.B := by
    rw [eq]
    exact inferInstanceAs (IsIntegral V)
  have dimz : topologicalKrullDim z.family.B ≤ z.d.pred := by
    rw [eq,dz]
    exact V.ι.isEmbedding.isInducing.topologicalKrullDim_le.trans baseDim
  have rpz : 0 < z.r := rz.symm ▸ rpos
  have dpz : 0 < z.d := dz.symm ▸ dpos
  have rd' := rz.trans rd
  have dd' := dz.trans dd
  have joinStep (p : Candidate (Subtype P)) (step : realizedStep P ⟨z,gz⟩ p)
      (drop : Candidate.decreases (measure P) ⟨z,gz⟩ p = true) : ∃ m, Tree z m := by
    apply atlasJoinLocal gz (recur z rd' dd') (Candidate.compile (measure P) ⟨z,gz⟩ p drop)
    exact fun k hk => (realized_compile P ⟨z,gz⟩ p step drop k hk).weaken (fun _ _ h => Or.inr h)
  have ftz := gz.t
  have smz := sdz.smooth
  by_cases valid : ∃ b, z.family.valid b
  case neg => exact joinStep (.terminal 0) (sourceEmptyRealized z gz valid) rfl
  have seeds := sameRankAtlas z rpz dpz dimz allz
    (fun f _ => fieldFibreBound_of_topological f)
  cases model z m rd' dd' giz sdz gz.good iz ftz stz (validPointIntegral z valid citations) (Nat.pos_of_ne_zero hm) valid seeds with
  | model j f incl p t' compat g empty pos dimension general =>
    obtain ⟨C,e⟩ := sameRankAtlas z rpz dpz dimz allz
      (fun f _ => fieldFibreBound_of_topological f) j
    obtain ⟨i,ok,val,step,drop⟩ :=
      target_stage z j C f incl p t' compat g empty solvers citations pos dimension general ext
    let stage := seedStage z j C.D C.chart C.x i
    have localChild (z : Option (Fin j)) : AtlasLocal (stage.realizedBranch val z).val := by
      cases z with
      | none => exact Stage.atlasBase gz stage val
      | some z => exact Stage.atlasPower gz stage val z
    let child : Option (Fin j) → Subtype P := fun z =>
      ⟨(stage.realizedBranch val z).val,localChild z⟩
    apply joinStep (.projection j (child none) (fun z => child (some z)))
    · exact step
    · simp only [Candidate.decreases,Bool.and_eq_true_iff,decide_eq_true_eq]
      exact ⟨Candidate.drops_complete (measure P) (stage.realizedBranch val none).property,
        fun z => Candidate.drops_complete (measure P) (stage.realizedBranch val (some z)).property⟩
#print axioms atlasLocalPowerSmoothSeed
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
variable {k : Type} [Field k] [CharZero k] {P : Ranked k → Prop}
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 800000


open ChildTags CategoryTheory.Limits
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

attribute [local instance] Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.ringR Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.alg
theorem atlasLocalIsoPowerSmoothSeed [Encodable k] [DecidableEq k] [Algebra R S] [Algebra.FiniteType R S]
    (comm : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (a : Ranked k) (ha : AtlasLocal a)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    (whole : ∀ z, topologicalKrullDim ↥(a.family.π ⁻¹' {z}) < a.r)
    (e : a.family.X ≅ Spec (CommRingCat.of S)) (u : a.family.B ≅ Spec (CommRingCat.of R))
    (sq : e.inv ≫ a.family.π = Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ u.inv)
    [LocallyOfFiniteType a.family.t]
    (n : ℕ) (dim : ringKrullDim (S ⊗[R] K) ≤ n)
    (D : ℕ) (bd : ringKrullDim R ≤ D) (hd₀ : D < a.d) (hn : n < a.r)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked k) (m : ℕ), d.r = a.r → d.d = a.d →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      Smooth d.family.t → GeometricallyIntegral d.family.t → 0 < m → (∃ b, d.family.valid b) →
      (∀ j, ∃ C : ChildTags.SeedAtlas d j, C.chart ≫ (d.family.powers.q j ≫ d.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap k C.R))) → AtlasPowerMap d) : ∃ m, Tree a m := by
  apply atlasLocalTransport a ha whole (CommRingCat.ofHom (algebraMap R S)) e u sq
  intro b hb hr hd gb fb
  have ihb : ∀ c : Smaller rank b, AtlasLocal c.val → ∃ m, Tree c.val m := by
    intro c hc
    have h := c.property
    change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (b.r,b.d) at h
    rw [hr,hd] at h
    exact ih ⟨c.val,h⟩ hc
  apply atlasLocalPowerSmoothSeed K L comm (u.inv ≫ a.family.t) _ _ b n dim D bd
    (hd₀.trans_eq hd.symm) (hn.trans_eq hr.symm) hb gb fb ihb solvers citations ext
  intro d m r s
  exact model d m (r.trans hr) (s.trans hd)
#print axioms atlasLocalIsoPowerSmoothSeed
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
variable {k : Type} [Field k] [CharZero k] {P : Ranked k → Prop}
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 800000


open ChildTags CategoryTheory.Limits
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

attribute [local instance] Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.ringR Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.alg
theorem atlasLocalFullSmoothSeed [Encodable k] [DecidableEq k] [Algebra R S] [Algebra.FiniteType R S]
    (comm : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (a : Ranked k) (ha : AtlasLocal a)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    (e : a.family.X ≅ Spec (CommRingCat.of S)) (u : a.family.B ≅ Spec (CommRingCat.of R))
    (sq : e.inv ≫ a.family.π = Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ u.inv)
    [LocallyOfFiniteType a.family.t]
    (fib : ∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r)
    (D : ℕ) (bd : topologicalKrullDim a.family.B ≤ D) (hd₀ : D < a.d) (hr : 0 < a.r)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked k) (m : ℕ), d.r = a.r → d.d = a.d →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      Smooth d.family.t → GeometricallyIntegral d.family.t → 0 < m → (∃ b, d.family.valid b) →
      (∀ j, ∃ C : ChildTags.SeedAtlas d j, C.chart ≫ (d.family.powers.q j ≫ d.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap k C.R))) → AtlasPowerMap d) : ∃ m, Tree a m := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have all (b : Spec (CommRingCat.of R)) : topologicalKrullDim ↥(g ⁻¹' {b}) < a.r := by
    let l : ↥(g ⁻¹' {b}) → ↥(a.family.π ⁻¹' {u.inv b}) := fun x =>
      ⟨e.inv x.val,by
        change (e.inv ≫ a.family.π) x.val = u.inv b
        rw [sq]
        exact congrArg (fun z : Spec (CommRingCat.of R) => u.inv z)
          (show g x.val = b from x.property)⟩
    have emb : Topology.IsInducing l := by
      apply Topology.IsInducing.subtypeVal.of_comp_iff.mp
      exact e.inv.isEmbedding.isInducing.comp Topology.IsInducing.subtypeVal
    exact lt_of_le_of_lt emb.topologicalKrullDim_le (fib _)
  have db : ringKrullDim R ≤ D :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).ge.trans
      (u.inv.isEmbedding.isInducing.topologicalKrullDim_le.trans bd)
  exact atlasLocalIsoPowerSmoothSeed K L comm a ha ih fib e u sq a.r.pred
    (atlasAffineGenericDim (E := K) all) D db hd₀ (Nat.pred_lt hr.ne') solvers citations ext model

#print axioms atlasLocalFullSmoothSeed
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 800000
variable {R S : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CommRing S] [IsDomain S]
variable {k : Type} [Field k] [CharZero k]

attribute [local instance] Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.ringR Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.alg
theorem atlasLocalFractionsSmoothSeed [Encodable k] [DecidableEq k] [Algebra R S] [Algebra.FiniteType R S]
    (inj : Function.Injective (algebraMap R S))
    (a : Ranked k) (ha : AtlasLocal a)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    (e : a.family.X ≅ Spec (CommRingCat.of S)) (u : a.family.B ≅ Spec (CommRingCat.of R))
    (sq : e.inv ≫ a.family.π = Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ u.inv)
    [LocallyOfFiniteType a.family.t]
    (fib : ∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r)
    (D : ℕ) (bd : topologicalKrullDim a.family.B ≤ D) (hd₀ : D < a.d) (hr : 0 < a.r)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked k) (m : ℕ), d.r = a.r → d.d = a.d →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      Smooth d.family.t → GeometricallyIntegral d.family.t → 0 < m → (∃ b, d.family.valid b) →
      (∀ j, ∃ C : ChildTags.SeedAtlas d j, C.chart ≫ (d.family.powers.q j ≫ d.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap k C.R))) → AtlasPowerMap d) : ∃ m, Tree a m := by
  let φ : k →+* R := (Spec.preimage (u.inv ≫ a.family.t)).hom
  let ψ : k →+* FractionRing R := (algebraMap R (FractionRing R)).comp φ
  have char : CharZero (FractionRing R) := charZero_of_injective_ringHom ψ.injective
  have faith : FaithfulSMul R (FractionRing S) :=
    (faithfulSMul_iff_algebraMap_injective R (FractionRing S)).mpr
      ((IsFractionRing.injective S (FractionRing S)).comp inj)
  letI := FractionRing.liftAlgebra R (FractionRing S)
  letI := FractionRing.isScalarTower_liftAlgebra R (FractionRing S)
  have eb : Algebra.EssFiniteType S (FractionRing S) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors S)
  have ea := Algebra.EssFiniteType.comp R S (FractionRing S)
  have ef := Algebra.EssFiniteType.of_comp R (FractionRing R) (FractionRing S)
  have comm : (algebraMap S (FractionRing S)).comp (algebraMap R S) =
      (algebraMap (FractionRing R) (FractionRing S)).comp (algebraMap R (FractionRing R)) :=
    (IsScalarTower.algebraMap_eq R S (FractionRing S)).symm.trans
      (IsScalarTower.algebraMap_eq R (FractionRing R) (FractionRing S))
  exact atlasLocalFullSmoothSeed (FractionRing R) (FractionRing S) comm a ha ih e u sq fib D bd hd₀ hr
    solvers citations ext model
#print axioms atlasLocalFractionsSmoothSeed
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [CharZero k]

attribute [local instance] Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.ringR Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.alg
theorem atlasLocalActualSmoothSeed [Encodable k] [DecidableEq k]
    (a : Ranked k) (ha : AtlasLocal a)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    [IsIntegral a.family.B] [IsIntegral a.family.X]
    [IsAffine a.family.B] [IsAffine a.family.X]
    [IsDominant a.family.π] [LocallyOfFiniteType a.family.π]
    [LocallyOfFiniteType a.family.t]
    (fib : ∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r)
    (D : ℕ) (bd : topologicalKrullDim a.family.B ≤ D) (hd₀ : D < a.d) (hr : 0 < a.r)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked k) (m : ℕ), d.r = a.r → d.d = a.d →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      Smooth d.family.t → GeometricallyIntegral d.family.t → 0 < m → (∃ b, d.family.valid b) →
      (∀ j, ∃ C : ChildTags.SeedAtlas d j, C.chart ≫ (d.family.powers.q j ≫ d.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap k C.R))) → AtlasPowerMap d) : ∃ m, Tree a m := by
  have nb : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  have rn : IsNoetherianRing Γ(a.family.B,⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top _⟩
  let e := a.family.X.isoSpec
  let u := a.family.B.isoSpec
  let g := e.inv ≫ a.family.π ≫ u.hom
  let f : Γ(a.family.B,⊤) →+* Γ(a.family.X,⊤) := (Spec.preimage g).hom
  have eq : Spec.map (CommRingCat.ofHom f) = g := Spec.map_preimage g
  have sq : e.inv ≫ a.family.π = Spec.map (CommRingCat.ofHom f) ≫ u.inv := by
    rw [eq]
    simp [g]
  have inj : Function.Injective f := by
    apply (ChildTags.candidate_dominant_iff u.inv f).mp
    rw [← sq]
    infer_instance
  letI := f.toAlgebra
  have ft : f.FiniteType := by
    change (CommRingCat.ofHom f).hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    rw [eq]
    unfold g
    infer_instance
  have alg : Algebra.FiniteType Γ(a.family.B,⊤) Γ(a.family.X,⊤) :=
    RingHom.finiteType_algebraMap.mp ft
  exact atlasLocalFractionsSmoothSeed (R := Γ(a.family.B,⊤)) (S := Γ(a.family.X,⊤)) inj a ha ih e u sq
    fib D bd hd₀ hr solvers citations ext model
#print axioms atlasLocalActualSmoothSeed
end Q473Plus.Effect.Payload.GeometricFamily.Ranked


namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
set_option maxHeartbeats 3600000
attribute [local instance] Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.ringR Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.alg
theorem atlasLocalGeometrySmoothSeed {k : Type} [Field k] [CharZero k] [Encodable k] [DecidableEq k] (a : Ranked k) [NoetherianSpace a.family.X]
    [LocallyOfFiniteType a.family.t] [LocallyOfFiniteType a.family.π] [IsAffine a.family.B]
    {D : ℕ} (dim : topologicalKrullDim a.family.B ≤ D)
    (ha : AtlasLocal a)
    {ι κ : Type} [Finite ι] [Finite κ]
    (U : ι → a.family.X.Opens) (Z : ι → Closeds a.family.X)
    (V : κ → a.family.B.Opens) (W : κ → Closeds a.family.B)
    (total : ∀ x : a.family.X, x ∈ a.family.total ↔ ∃ i, x ∈ U i ∧ x ∈ Z i)
    (base : ∀ b : a.family.B, b ∈ a.family.base ↔ ∃ i, b ∈ V i ∧ b ∈ W i)
    (hd : D < a.d)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    (hr : 0 < a.r)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked k) (m : ℕ), d.r = a.r → d.d = a.d →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      Smooth d.family.t → GeometricallyIntegral d.family.t → 0 < m → (∃ b, d.family.valid b) →
      (∀ j, ∃ C : ChildTags.SeedAtlas d j, C.chart ≫ (d.family.powers.q j ≫ d.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap k C.R))) → AtlasPowerMap d) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  apply atlasLocalIntegralTrees a dim ha U Z V W total base hd ih
  intro b br bd ib ix af dom tb pb db fib ab gb
  have ihb : ∀ c : Smaller rank b, AtlasLocal c.val → ∃ m, Tree c.val m := by
    intro c hc
    have h := c.property
    change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (b.r,b.d) at h
    rw [br,bd] at h
    exact ih ⟨c.val,h⟩ hc
  apply atlasLocalActualSmoothSeed b gb ihb fib D db (hd.trans_eq bd.symm) (hr.trans_eq br.symm)
    solvers citations ext
  intro d m r s
  exact model d m (r.trans br) (s.trans bd)
#print axioms atlasLocalGeometrySmoothSeed
end Q473Plus.Effect.Payload.GeometricFamily.Ranked


namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option maxHeartbeats 4400000

attribute [local instance] Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.ringR Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.alg
theorem atlasRecursiveGeometrySmoothSeed {k : Type} [Field k] [CharZero k] [Encodable k] [DecidableEq k]
    (a : Ranked k) (ha : AtlasLocal a)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked k) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      Smooth d.family.t → GeometricallyIntegral d.family.t → 0 < m → (∃ b, d.family.valid b) →
      (∀ j, ∃ C : ChildTags.SeedAtlas d j, C.chart ≫ (d.family.powers.q j ≫ d.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap k C.R))) → AtlasPowerMap d) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  suffices h : ∃ m, Tree a m by
    obtain ⟨m,t⟩ := h
    exact ⟨m,t,t.sound⟩
  refine atlasRecursiveTree ?_ a ha
  intro b hb dim ih
  by_cases zero : b.r = 0 ∨ b.d = 0
  · apply Tree.join b (.finite 0)
    · intro n occ
      have bound := empty_split b zero n occ
      cases bound with
      | finite le => exact .finite le
    · intro c hc
      simp [Machine.support] at hc
  have rd := not_or.mp zero
  have bd : topologicalKrullDim b.family.B ≤ b.d.pred := by
    unfold topologicalKrullDim at dim ⊢
    have hh := Order.krullDim_lt_coe_iff.mp dim
    unfold Order.krullDim
    exact iSup_le fun l => Nat.cast_le.mpr (Nat.le_pred_of_lt (hh l))
  have := hb.t
  have := hb.π
  have := hb.aff
  have := hb.compact
  have nb : IsLocallyNoetherian b.family.B := LocallyOfFiniteType.isLocallyNoetherian b.family.t
  have nx : IsLocallyNoetherian b.family.X := LocallyOfFiniteType.isLocallyNoetherian b.family.π
  have ns : AlgebraicGeometry.IsNoetherian b.family.X := by constructor
  obtain ⟨ι,fi,U,Z,total⟩ := hb.total
  obtain ⟨κ,fk,V,W,base⟩ := hb.base
  obtain ⟨m,t,_⟩ := atlasLocalGeometrySmoothSeed b bd hb.toLocal U Z V W total base (Nat.pred_lt rd.2)
    ih (Nat.pos_of_ne_zero rd.1) solvers citations ext (fun d m _ _ => model d m)
  exact ⟨m,t⟩
#print axioms atlasRecursiveGeometrySmoothSeed
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
set_option maxHeartbeats 4600000

attribute [local instance] Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.ringR Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.alg
theorem atlasCutChartsSmoothSeed {K I : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Fintype I] {T : I → Type} [∀ i, Finite (T i)]
    (eqs : ∀ i, Set (MvPolynomial (T i) K)) (D : ℕ)
    (good : ∀ i e, 1 ≤ e → e ≤ D → (cutRanked (eqs i) e).family.FibreAt ℂ)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked K) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      Smooth d.family.t → GeometricallyIntegral d.family.t → 0 < m → (∃ b, d.family.valid b) →
      (∀ j, ∃ C : ChildTags.SeedAtlas d j, C.chart ≫ (d.family.powers.q j ≫ d.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K C.R))) → AtlasPowerMap d) :
    ∃ b : I → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ D → Tree (cutRanked (eqs i) e) (b i e)) ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ D → ∀ {Y : Type} (chart : (Σ i, points (eqs i) L) → Y),
        Function.Surjective chart → Finite Y ∧ Nat.card Y ≤ ∑ i, degreeMaximum D (b i) := by
  classical
  have each (i : I) (e : ℕ) : ∃ n, 1 ≤ e → e ≤ D → Tree (cutRanked (eqs i) e) n := by
    by_cases h : 1 ≤ e ∧ e ≤ D
    · obtain ⟨n,t,_⟩ := atlasRecursiveGeometrySmoothSeed _ (atlasCut (eqs i) e (good i e h.1 h.2))
        solvers citations ext model
      exact ⟨n,fun _ _ => t⟩
    · exact ⟨0,fun he hd => (h ⟨he,hd⟩).elim⟩
  choose b hb using each
  refine ⟨b,hb,?_⟩
  intro L _ _ _ hd Y chart cover
  exact cut_degree_charts eqs D b (fun i e lo hi => (hb i e lo hi).sound) hd chart cover
#print axioms atlasCutChartsSmoothSeed
end Q473Plus.Effect.Degree

namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily Ranked
open UniformBombieriLang.BirationalTypes
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.ringR Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.alg
theorem atlasComplexChartsSmoothSeed {R I : Type} [Field R] [CharZero R] [Encodable R] [DecidableEq R]
    [Fintype I] {J : I → Type} [∀ i, Finite (J i)]
    (A : ∀ i, Set (MvPolynomial (J i) R)) (D : ℕ)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (geometry : ∀ {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t)
    (gt : ∀ i, ∀ {K : Type} [Field K] [Algebra ℂ K]
      (ι : R →+* ℂ) (y : algebraPoints (MvPolynomial.map ι '' A i) K),
      GeneralType ℂ (IntermediateField.adjoin ℂ (Set.range y.val)))
    (model : ∀ (d : Ranked R) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      Smooth d.family.t → GeometricallyIntegral d.family.t → 0 < m → (∃ b, d.family.valid b) →
      (∀ j, ∃ C : ChildTags.SeedAtlas d j, C.chart ≫ (d.family.powers.q j ≫ d.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap R C.R))) → AtlasPowerMap d) :
    ∃ b : I → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ D → Tree (cutRanked (A i) e) (b i e)) ∧
      ∀ (L : Type) [Field L] [Algebra R L] [FiniteDimensional R L],
        Module.finrank R L ≤ D → ∀ {Y : Type} (chart : (Σ i, points (A i) L) → Y),
        Function.Surjective chart → Finite Y ∧ Nat.card Y ≤ ∑ i, degreeMaximum D (b i) := by
  apply atlasCutChartsSmoothSeed A D _ solvers citations ext model
  intro i d _ _
  exact cut_general_at (A i) d ℂ (scheme_references citations) geometry (gt i)
#print axioms atlasComplexChartsSmoothSeed
end Q473Plus.Effect.Degree

namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily Ranked
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof Atlas Atlas.Query
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.ringR Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.alg
theorem atlasHitCountSmoothSeed {R I : Type} [Field R] [NumberField R] [Algebra R ℂ] [Encodable R] [DecidableEq R]
    [Fintype I] {J : I → Type} [∀ i, Finite (J i)]
    (A : ∀ i, Set (MvPolynomial (J i) R)) (D : ℕ)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (geometry : ∀ {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t)
    (gt : ∀ i, ∀ {K : Type} [Field K] [Algebra ℂ K]
      (ι : R →+* ℂ) (y : algebraPoints (MvPolynomial.map ι '' A i) K),
      GeneralType ℂ (IntermediateField.adjoin ℂ (Set.range y.val)))
    (ref : SimmonsTowsner (AlgebraicClosure R))
    (charts : ∀ (d : Ranked R) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      Smooth d.family.t → GeometricallyIntegral d.family.t → 0 < m → (∃ b, d.family.valid b) →
      (∀ j, ∃ C : ChildTags.SeedAtlas d j, C.chart ≫ (d.family.powers.q j ≫ d.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap R C.R))) → Ranked.ChildTags.HitPowerData d) :
    ∃ b : I → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ D → Tree (cutRanked (A i) e) (b i e)) ∧
      ∀ (L : Type) [Field L] [Algebra R L] [FiniteDimensional R L],
        Module.finrank R L ≤ D → ∀ {Y : Type} (chart : (Σ i, points (A i) L) → Y),
        Function.Surjective chart → Finite Y ∧ Nat.card Y ≤ ∑ i, degreeMaximum D (b i) := by
  apply atlasComplexChartsSmoothSeed A D solvers citations ext geometry gt
  intro d m gi sm good ib ft st it hm valid seeds
  exact (charts d m gi sm good ib ft st it hm valid seeds).descend ref
#print axioms atlasHitCountSmoothSeed
end Q473Plus.Effect.Degree


