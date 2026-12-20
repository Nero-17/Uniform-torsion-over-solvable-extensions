import Q473Plus.Effect.FieldSearch
import SearchThresholdActual
import SearchBoundAtlasSearch
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 4500
variable {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (solver : Input × ℤ →. Cut)
structure AtlasFieldDisc (K Ω : Type) [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (solver : Input × ℤ →. Cut) where
  L : Type
  [fieldL : Field L]
  [countableL : Countable L]
  [decL : DecidableEq L]
  [encL : Encodable L]
  [extensions : Algebra K L]
  [finiteL : FiniteDimensional K L]
  [numberL : NumberField L]
  [omegaL : Algebra L Ω]
  m : ℕ
  z : ℕ
  w : Fin m → L
  hw : Algebra.adjoin K (Set.range w) = ⊤
  F : List (Formula K (Fin m))
  hF : relations w F
  basis : z = Module.finrank ℚ L
  M : Fin z → Matrix (Fin z) (Fin z) ℤ
  table : (NumberField.discr L).natAbs ≤ traceDiscriminant M
  α : L
  field : Coeff
  hf : Represents field α
  solve : Query L Empty → Bool
  correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω)
  empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π
  solverCorrect : uniformLogSolver solver

attribute [local instance] AtlasFieldDisc.fieldL AtlasFieldDisc.countableL AtlasFieldDisc.decL
  AtlasFieldDisc.encL AtlasFieldDisc.extensions AtlasFieldDisc.finiteL AtlasFieldDisc.numberL AtlasFieldDisc.omegaL

variable {solver} (D : AtlasFieldDisc K Ω solver) {a₀ : Ranked K} {n : ℕ} (C : SeedAtlas a₀ n)
    [LocallyOfFiniteType (a₀.family.powers.q n ≫ a₀.family.t)]
    (base : C.chart ≫ (a₀.family.powers.q n ≫ a₀.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)

theorem AtlasFieldDisc.applySolver {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of D.L)) [Smooth π] [IsProper π]
    {q : ℕ} (g : X ⟶ projective (Fin q)) [IsClosedImmersion (prod.lift π g)]
    (B : X.Modules) (hb : fixedCanonical π B) : prescribedEmpty (n:=q) π B g solver :=
  prescribedEmpty_of_canonical π (D.empty π) B hb g solver (D.solverCorrect π g B) q

def AtlasFieldDisc.dominates (a₀ : Ranked K) (n : ℕ) : Prop :=
  let L := D.L
  ∃ (q : ℕ) (X : Scheme.{0}) (_ : IsIntegral X)
      (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective (Fin q)),
      IsClosedImmersion (prod.lift π g) ∧ Smooth π ∧ IsProper π ∧ GeometricallyIrreducible π ∧
      ∃ (D : X.Modules) (dim : ℕ), fixedCanonical π D ∧ topologicalKrullDim X = dim ∧
      0 < dim ∧ ratioDimension π D = dim ∧
      ∃ e : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K),
        e = Spec.map (CommRingCat.ofHom (algebraMap K L)) ∧
        IrreducibleSpace ↥(pullback (a₀.family.powers.q n ≫ a₀.family.t) e) ∧
        ∃ (Y : Scheme.{0}) (_ : Nonempty Y)
          (j : Y ⟶ pullback (a₀.family.powers.q n ≫ a₀.family.t) e) (p : Y ⟶ X),
          IsOpenImmersion j ∧ IsDominant p ∧ p ≫ π = j ≫ pullback.snd _ e

def AtlasFieldDisc.generate : ℕ → Option RawRequest :=
  atlasSearchDisc C base D.w D.hw D.F D.hF D.basis D.M D.table D.α D.field D.hf solver ext D.solve large D.correct ref refs (fun π => fixed_canonical_exists π) D.empty D.applySolver

theorem AtlasFieldDisc.safe (v : ℕ) (b : RawRequest)
    (hv : D.generate C base ext large ref refs v = some b) : planValid C Ω solver b :=
  atlasSearch_safeDisc C base D.w D.hw D.F D.hF D.basis D.M D.table D.α D.field D.hf solver ext D.solve large D.correct ref refs (fun π => fixed_canonical_exists π) D.empty D.applySolver v b hv

theorem AtlasFieldDisc.hit (h : D.dominates a₀ n) :
    ∃ v b, D.generate C base ext large ref refs v = some b := by
  obtain ⟨q,X,integ,π,g,cl,sm,pr,irr,B,dim,can,dimension,hd,general,e,he,ir,Y,ne,j,p,op,dom,compat⟩ := h
  exact atlasSearch_hitDisc C base D.w D.hw D.F D.hF D.basis D.M D.table D.α D.field D.hf solver ext D.solve large D.correct ref refs (fun π => fixed_canonical_exists π) D.empty D.applySolver π g B can dimension hd general e he j p compat

#print axioms AtlasFieldDisc.safe
#print axioms AtlasFieldDisc.hit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
