import CommonHitCount
import AtlasScopedCutOrder
import HilbertAffineCover
import HilbertDecidedCut
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem scoped_hit_count {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (interp : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertChartInterpretation U p q f id valid orbit D L))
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
      0 < m → Ranked.ChildTags.HitPowerData d) :
    ∃ b : U.I₀ → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ degree → Tree (cutRanked (hilbertEquations (E i)) e) (b i e)) ∧
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧ IsIso g ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ degree →
        Finite (markedPoints q L) ∧ Nat.card (markedPoints q L) ≤ degreeMaximum degree (fun e => ∑ i, b i e) := by
  obtain ⟨b,trees,count⟩ := atlasScopedCutOrder (fun i => hilbertEquations (E i)) degree
    (fun i e _ _ => cut_general_at (hilbertEquations (E i)) e ℂ (scheme_references refs) geometry (gt i))
    solvers refs ext (fun d m loc aff gi sm good ib ft hm => (data d m loc aff gi sm good ib ft hm).descend ref)
  obtain ⟨g,hg,hbase,iso⟩ := recognize_hilbert_atlas U p q refs f mapBase id 1
    (fieldDecision decideAtlas α field rep)
    (fun L _ _ _ => fieldDecision_correct (Ω := L) decideAtlas α field rep decideAtlas_correct)
    valid orbit D ok interp
  refine ⟨b,trees,g,hg,hbase,iso,?_⟩
  intro L _ _ _ hd
  obtain ⟨chart,surj⟩ := hilbert_affine_cover U p E charts base L
  exact hilbert_points_bound g hbase (count L hd chart surj)
#print axioms scoped_hit_count
end Q473Plus.Effect.Payload
