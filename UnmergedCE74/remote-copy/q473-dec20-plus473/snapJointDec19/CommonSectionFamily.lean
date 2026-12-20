import CommonNegative
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

inductive DominantSectionData [Algebra K ℂ] (a : Ranked K) : Prop where
  | chart (n c b m : ℕ) (model : Query K (Fin c)) (z : Fin c → ℂ) (ok : Query.holds id model z)
    (E : List (Formula K (Fin b ⊕ Fin c)))
    (P : List (Formula K (Fin m))) (f : Formula K (Fin (m+c)))
    [IsDomain (affineEquations (E.map (specializeGraphParameter z)))]
    (φ : Spec (CommRingCat.of (affineEquations ((sourceParamTable P f).map (specializeGraphParameter z)))) ⟶
      Spec (CommRingCat.of (affineEquations (E.map (specializeGraphParameter z)))))
    [IsDominant φ]
    (sq : φ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineEquations (E.map (specializeGraphParameter z))))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineEquations ((sourceParamTable P f).map (specializeGraphParameter z))))))
    (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (x : Fin m → C.R) (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (hp : relations x P)
    (realize : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L),
      Query.holds id model (fun i => (y i : AlgebraicClosure K)) →
      ∃ (H : Fin b → List (Formula L (Fin b))) (i : Fin b)
        (X : Scheme.{0}) (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective (Fin b)),
        IsIntegral X ∧ IsClosedImmersion (prod.lift π g) ∧ Smooth π ∧ GeometricallyIrreducible π ∧
        allPatchRelations π g (Equiv.refl _) H ∧
        H i = E.map (specializeGraphParameter y) ∧
          emptyLogReference (equationBase H) ∧
          ∃ dim : ℕ, 0 < dim ∧ topologicalKrullDim (equationTarget H) = dim ∧
            ∀ [inst : IsIntegral (equationTarget H)], NegativeSectionProof (equationBase H) dim) :
    DominantSectionData a

theorem DominantSectionData.model [Algebra K ℂ] {a : Ranked K} (v : DominantSectionData a)
    (refs : SchemeCitations) : DominantModelData a := by
  cases v with
  | chart n c b m model z ok E P f φ sq C base x hx hp realize =>
    refine .chart n c b m model z ok E P f φ sq C base x hx hp ?_
    intro L nf fin dec enc y check
    obtain ⟨H,i,X,π,g,ix,closed,sm,gi,r,same,empty,dim,pos,h,sections⟩ := realize L y check
    refine ⟨H,i,X,π,g,ix,closed,sm,gi,r,same,empty,dim,pos,h,?_⟩
    intro inst
    exact (sections (inst := inst)).ratio refs h pos
#print axioms DominantSectionData.model
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem section_family_count {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (chartsData : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertScopedFamily (L := L) H u U p families ambient valid orbit D))
    [Fintype U.I₀] {r : U.I₀ → ℕ}
    (E : ∀ i, List (Formula K (Fin (r i))))
    (charts : ∀ i, U.X i ≅ Spec (.of (affineEquations (E i))))
    (base : ∀ i, (charts i).hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap K (affineEquations (E i)))) = U.f i ≫ p)
    (degree : ℕ)
    (solvers : primeSolverReference) (ext : NormalizedExtension)
    (geometry : ∀ {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t)
    (gt : ∀ i, ∀ {M : Type} [Field M] [Algebra ℂ M]
      (ι : K →+* ℂ) (y : algebraPoints (MvPolynomial.map ι '' hilbertEquations (E i)) M),
      GeneralType ℂ (IntermediateField.adjoin ℂ (Set.range y.val)))
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (data : ∀ (d : Ranked K) (m : ℕ),
      AtlasLocal d → (∃ A : CommRingCat.{0}, Nonempty (d.family.B ≅ Spec A)) →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → Ranked.ChildTags.DominantSectionData d) :
    ∃ b : U.I₀ → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ degree → Tree (cutRanked (hilbertEquations (E i)) e) (b i e)) ∧
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧ IsIso g ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ degree →
        Finite (markedPoints q L) ∧ Nat.card (markedPoints q L) ≤ degreeMaximum degree (fun e => ∑ i, b i e) := by
  exact dominant_family_count U p q refs H u families α field rep valid orbit D ok
    ambient chartsData E charts base degree solvers ext geometry gt ref
    (fun d m loc aff gi sm good ib ft hm => (data d m loc aff gi sm good ib ft hm).model refs)
#print axioms section_family_count
end Q473Plus.Effect.Payload

