import Q473HilbertChartKernel
import HilbertReal24Top
import HilbertOverlap

import HilbertSmoothClassified
import ClassDominant
import ClassPurity
import CommonChartCount
import HilbertChartScoped
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_smooth_classified_count_marked_representatives {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (g₀ : X ⟶ Y) (localMaps : ∀ i, U.f i ≫ g₀ = H.maps U p families i)
    (represent : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
      (y : markedPoints q L), ∃ a : hilbertChartPoints U p L,
        H.fibre (families a.1) a.2 = H.fibre H.universalFamily473 y ∧
        ∀ b : hilbertChartPoints U p L,
          H.fibre (families b.1) b.2 = H.fibre H.universalFamily473 y →
          b.2.val ≫ U.f b.1 = a.2.val ≫ U.f a.1)
    (components :
      (∀ C : irreducibleComponents X,
        ∃ z : X, IsGenericPoint z C.val ∧ g₀ z = genericPoint Y) ∨
      ((∀ x : X, ∃ V : Set X, IsOpen V ∧ IsIrreducible V ∧ x ∈ V) ∧
       (∀ C : irreducibleComponents X,
        ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ g₀ '' C.val)))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (chartsData : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertChartCones (L := L) H u U p families ambient valid orbit D))
    [Fintype U.I₀] [∀ i, IsAffine (U.X i)]
    (degree : ℕ)
    (solvers : primeSolverReference) (ext : NormalizedExtension)
    (geometry : ∀ {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t)
    (gt : ∀ i, ∀ {M : Type} [Field M] [Algebra ℂ M]
      (ι : K →+* ℂ) (y : algebraPoints (MvPolynomial.map ι '' hilbertEquations (hilbertChartEquations U p i)) M),
      GeneralType ℂ (IntermediateField.adjoin ℂ (Set.range y.val)))
    (ref : SimmonsTowsner (AlgebraicClosure K))
    (complexRef : SimmonsTowsner ℂ)
    (empty : ∀ {L : Type} [Field L] [NumberField L] {Y : Scheme.{0}}
      (t : Y ⟶ Spec (CommRingCat.of L)), emptyLogReference t)
    (charts : ∀ (d : Ranked K) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      Smooth d.family.t → GeometricallyIntegral d.family.t → 0 < m → (∃ b, d.family.valid b) →
      ChildTags.DominantChartInput d) :
    ∃ b : U.I₀ → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ degree → Tree (cutRanked (hilbertEquations (hilbertChartEquations U p i)) e) (b i e)) ∧
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧ IsIso g ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ degree →
        ∀ (W : Type) (_ : W ↪ H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L)))),
          Finite W ∧ Nat.card W ≤ ∑ i, degreeMaximum degree (b i) := by
  have base : g₀ ≫ q = p := by
    apply U.hom_ext
    intro i
    rw [← Category.assoc, localMaps i, H.maps_base U p families i]
  haveI : UniversallyInjective g₀ := by
    apply geometric_injective
    intro L _ _ x y e
    letI := (Spec.preimage (x ≫ p)).hom.toAlgebra
    have hx : x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L)) :=
      (Spec.map_preimage (x ≫ p)).symm
    have hy : y ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
      calc
        y ≫ p = (y ≫ g₀) ≫ q := by rw [Category.assoc, base]
        _ = (x ≫ g₀) ≫ q := congrArg (fun t => t ≫ q) e.symm
        _ = _ := by rw [Category.assoc, base, hx]
    obtain ⟨i, a, ha⟩ := hilbert_lift_field_point U x
    obtain ⟨j, b, hb⟩ := hilbert_lift_field_point U y
    let A : hilbertChartPoints U p L := ⟨i, a, by rw [← Category.assoc, ha, hx]⟩
    let B : hilbertChartPoints U p L := ⟨j, b, by rw [← Category.assoc, hb, hy]⟩
    have hv : hilbertLocalValue U p q (H.maps U p families) (H.maps_base U p families) A =
        hilbertLocalValue U p q (H.maps U p families) (H.maps_base U p families) B := by
      apply Subtype.ext
      change a ≫ H.maps U p families i = b ≫ H.maps U p families j
      rw [← localMaps i, ← localMaps j, ← Category.assoc, ← Category.assoc, ha, hb]
      exact e
    let t := hilbertLocalValue U p q (H.maps U p families) (H.maps_base U p families) A
    obtain ⟨c, _, uniq⟩ := represent L t
    have fa : H.fibre (families A.1) A.2 = H.fibre H.universalFamily473 t :=
      (H.universalFamily473_chart U p families A).symm
    have fb := ((H.chartKernel473 U p families A B).mp hv).symm.trans fa
    exact ha.symm.trans (((uniq A fa).trans (uniq B fb).symm).trans hb)
  haveI : Surjective g₀ := by
    apply geometric_surjective
    intro L _ _ y
    letI := (Spec.preimage (y ≫ q)).hom.toAlgebra
    let t : markedPoints q L := ⟨y, (Spec.map_preimage (y ≫ q)).symm⟩
    obtain ⟨a, ha⟩ := (H.chartImage473 U p families t).mpr (by
      obtain ⟨a, h, _⟩ := represent L t
      exact ⟨a, h⟩)
    refine ⟨a.2.val ≫ U.f a.1, ?_⟩
    change (a.2.val ≫ U.f a.1) ≫ g₀ = y
    rw [Category.assoc, localMaps]
    exact congrArg Subtype.val ha
  have bij : Function.Bijective g₀ := ⟨g₀.injective, g₀.surjective⟩
  haveI : IsIntegral X := by
    rcases components with dom | ⟨chart, images⟩
    · exact hilbert_integral_of_generic_images g₀ bij dom
    · exact hilbert_integral_of_component_images g₀ bij chart images
  obtain ⟨b,trees,g,hg,hbase,iso,count⟩ := hilbert_smooth_classified_count
    U p q refs H u families α field rep valid orbit D ok ambient chartsData degree
    solvers ext geometry gt ref complexRef empty charts
  have eq : g = g₀ := by
    apply U.hom_ext
    intro i
    exact (hg i).trans (localMaps i).symm
  subst g
  exact ⟨b,trees,g₀,localMaps,hbase,iso,count⟩

#print axioms hilbert_smooth_classified_count_marked_representatives
end Q473Plus.Effect.Payload




