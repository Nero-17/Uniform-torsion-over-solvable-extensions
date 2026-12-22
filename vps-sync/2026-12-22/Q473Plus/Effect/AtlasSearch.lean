import Q473Plus.Effect.AtlasSafe
import Q473Plus.Effect.EquationAtlasComplete
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
variable {L Ω : Type} [Field L] [Countable L] [DecidableEq L] [Encodable L]
  [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4500
variable {K : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Algebra K L] [FiniteDimensional K L] [NumberField L] [Algebra K Ω]
    {a₀ : Ranked K} {n m z : ℕ} (C : SeedAtlas a₀ n)
    [LocallyOfFiniteType (a₀.family.powers.q n ≫ a₀.family.t)]
    (base : C.chart ≫ (a₀.family.powers.q n ≫ a₀.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (w : Fin m → L) (hw : Algebra.adjoin K (Set.range w) = ⊤)
    (F : List (Formula K (Fin m))) (hF : relations w F)
    (basis : Module.Basis (Fin z) ℤ (𝓞 L))
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix basis (basis i))
    (α : L) (field : Coeff) (hf : Represents field α)
    (solver : Input × ℤ →. Cut) (ext : NormalizedExtension)
    (solve : Query L Empty → Bool) (large : ℵ₀ < #Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)
    (canon : ∀ {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
      [Smooth π] [IsProper π], ∃ D, fixedCanonical π D)
    (empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)
    (applySolver : ∀ {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
      [Smooth π] [IsProper π] {q : ℕ} (g : X ⟶ projective (Fin q))
      [IsClosedImmersion (prod.lift π g)], ∀ D, fixedCanonical π D → prescribedEmpty (n := q) π D g solver)

def atlasTrial (q index code dim v : ℕ) : Option RawRequest :=
  match atlasDecode (n:=q) α index with
  | none => none
  | some P =>
    if h : equationAtlasCheck solve P code = true then
      if t : dimensionAtlasCheck solve ref correct P code h dim = true then
        scanCheckedAtlas C base w hw F hF basis M table α field hf solver ext solve large correct ref refs canon empty applySolver P code dim h t v
      else none
    else none

def atlasSearch (k : ℕ) : Option RawRequest :=
  let t := Encodable.decode (α:= ℕ × ℕ × ℕ × ℕ × ℕ) k
  t.bind fun x => atlasTrial C base w hw F hF basis M table α field hf solver ext solve large correct ref refs canon empty applySolver x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

theorem atlasSearch_safe (k : ℕ) (req : RawRequest)
    (h : atlasSearch C base w hw F hF basis M table α field hf solver ext solve large correct ref refs canon empty applySolver k = some req) : planValid C Ω solver req := by
  unfold atlasSearch at h
  obtain ⟨⟨q,index,code,dim,v⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  change atlasTrial C base w hw F hF basis M table α field hf solver ext solve large correct ref refs canon empty applySolver q index code dim v = some req at h
  unfold atlasTrial at h
  split at h
  · contradiction
  next P eq =>
    split at h
    next accept =>
      split at h
      next verified =>
        exact executeAtlas_spec C w hw F hF M α field hf P solve dim _ _ _ _
          (atlasSafe C base w hw F hF basis M table α field hf solver ext solve large correct ref refs canon empty applySolver P code dim accept verified) v req h
      · contradiction
    · contradiction

theorem atlasSearch_hit
    {q : ℕ} {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
    (g : X ⟶ projective (Fin q)) [IsClosedImmersion (prod.lift π g)]
    [Smooth π] [IsProper π] [GeometricallyIrreducible π]
    (D : X.Modules) (can : fixedCanonical π D)
    {dim : ℕ} (dimension : topologicalKrullDim X = dim) (hd : 0 < dim)
    (general : ratioDimension π D = dim)
    (e : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    (he : e = Spec.map (CommRingCat.ofHom (algebraMap K L)))
    [IrreducibleSpace ↥(pullback (a₀.family.powers.q n ≫ a₀.family.t) e)]
    {Y : Scheme.{0}} [Nonempty Y]
    (j : Y ⟶ pullback (a₀.family.powers.q n ≫ a₀.family.t) e) [IsOpenImmersion j]
    (p : Y ⟶ X) [IsDominant p] (compat : p ≫ π = j ≫ pullback.snd _ e) :
    ∃ k req, atlasSearch C base w hw F hF basis M table α field hf solver ext solve large correct ref refs canon empty applySolver k = some req := by
  obtain ⟨index,P,dec,all⟩ := atlasDecode_projective α hf.2 π g (Equiv.refl _)
  obtain ⟨code,accept⟩ := equation_atlas_complete π g (Equiv.refl _) P all solve ref correct
  let i := (liveIndices P).min' ((equation_atlas_check_iff solve ref correct P).mp ⟨code,accept⟩).1.1
  let u : live g := ⟨i,(liveIndices_spec π g (Equiv.refl _) P all i).mp (Finset.min'_mem _ _)⟩
  have positive : dimensionAtlasCheck solve ref correct P code accept dim = true := by
    unfold dimensionAtlasCheck
    rw [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hd,(projective_trace π g (Equiv.refl _) P
      (allPatchRelations.liveOnly _ _ _ _ all) u (firstValid solve ref correct P code accept) dim).mpr dimension⟩
  have good := atlas_model_scan π g C base w hw F hF basis M table α field hf solver ext P all
    refs (applySolver π g) D can (empty π) dimension hd solve large correct
    (checkedLive solve P code accept ref correct)
  have spec := executeAtlas_spec C w hw F hF M α field hf P solve dim _ _ _ _ good
  obtain ⟨v,req,hv⟩ := spec.2 general e he j p compat
  refine ⟨Encodable.encode (q,index,code,dim,v),req,?_⟩
  unfold atlasSearch
  simp only [Encodable.encodek,Option.bind_some]
  change atlasTrial C base w hw F hF basis M table α field hf solver ext solve large correct ref refs canon empty applySolver q index code dim v = some req
  unfold atlasTrial
  rw [dec]
  dsimp only
  rw [dite_eq_left accept,dite_eq_left positive]
  exact hv

def atlasQuery (machine : Nat.Partrec.Code) (impl : Implements machine solver)
    (witness : ∃ (q : ℕ) (X : Scheme.{0}) (_ : IsIntegral X)
      (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective (Fin q)),
      IsClosedImmersion (prod.lift π g) ∧ Smooth π ∧ IsProper π ∧ GeometricallyIrreducible π ∧
      ∃ (D : X.Modules) (dim : ℕ), fixedCanonical π D ∧ topologicalKrullDim X = dim ∧
      0 < dim ∧ ratioDimension π D = dim ∧
      ∃ e : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K),
        e = Spec.map (CommRingCat.ofHom (algebraMap K L)) ∧
        IrreducibleSpace ↥(pullback (a₀.family.powers.q n ≫ a₀.family.t) e) ∧
        ∃ (Y : Scheme.{0}) (_ : Nonempty Y)
          (j : Y ⟶ pullback (a₀.family.powers.q n ≫ a₀.family.t) e) (p : Y ⟶ X),
          IsOpenImmersion j ∧ IsDominant p ∧ p ≫ π = j ≫ pullback.snd _ e) :
    {Q : Query K (Fin C.m) // validPlanQuery C Ω Q} := by
  refine runValidPlan C Ω machine solver impl (atlasSearch C base w hw F hF basis M table α field hf solver ext solve large correct ref refs canon empty applySolver) (atlasSearch_safe C base w hw F hF basis M table α field hf solver ext solve large correct ref refs canon empty applySolver) ?_
  obtain ⟨q,X,integ,π,g,cl,sm,pr,irr,D,dim,can,dimension,hd,general,e,he,ir,Y,ne,j,p,op,dom,compat⟩ := witness
  exact atlasSearch_hit C base w hw F hF basis M table α field hf solver ext solve large correct ref refs canon empty applySolver π g D can dimension hd general e he j p compat
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
