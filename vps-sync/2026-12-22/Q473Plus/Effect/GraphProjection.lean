import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Graph
variable {X Y : Scheme.{u}}

theorem surjective_of_geometric_surjective (f : X ⟶ Y)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K],
      Function.Surjective (fun g : Spec (.of K) ⟶ X ↦ g ≫ f)) : Surjective f := by
  rw [surjective_iff]
  intro y
  let K := Y.residueField y
  let p := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  obtain ⟨g, hg⟩ := h (AlgebraicClosure K) (p ≫ Y.fromSpecResidueField y)
  change g ≫ f = _ at hg
  refine ⟨g (IsLocalRing.closedPoint _), ?_⟩
  change (g ≫ f) (IsLocalRing.closedPoint _) = y
  rw [hg]
  exact Y.fromSpecResidueField_apply y _

theorem finite_of_proper_geometric_bijective (f : X ⟶ Y) [IsProper f]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K],
      Function.Bijective (fun g : Spec (.of K) ⟶ X ↦ g ≫ f)) :
    IsFinite f ∧ UniversallyInjective f ∧ Surjective f := by
  have hi : UniversallyInjective f := by
    apply (UniversallyInjective.iff_diagonal f).mpr
    apply surjective_of_geometric_surjective
    intro K _ _ g
    have he : g ≫ pullback.fst f f = g ≫ pullback.snd f f :=
      (h K).1 (by simp [pullback.condition])
    refine ⟨g ≫ pullback.fst f f, ?_⟩
    apply pullback.hom_ext <;> simp [he]
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite f, hi,
    surjective_of_geometric_surjective f (fun K _ _ ↦ (h K).2)⟩
end Q473Graph
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace Q473Graph
variable {X Y : Scheme.{u}}

theorem residueIso (f : X ⟶ Y) [UniversallyInjective f] (x : X)
    [CharZero (Y.residueField (f x))] : IsIso (f.residueFieldMap x) := by
  have h : Function.Injective f ∧ ∀ z, (f.residueFieldMap z).hom.IsPurelyInseparable :=
    ((tfae_universallyInjective f).out 1 3).mp (inferInstance : UniversallyInjective f)
  have hp := h.2 x
  algebraize [(f.residueFieldMap x).hom]
  rw [ConcreteCategory.isIso_iff_bijective]
  exact IsPurelyInseparable.bijective_algebraMap_of_isSeparable
    (Y.residueField (f x)) (X.residueField x)

theorem genericResidueIso (X : Scheme.{u}) [IsIntegral X] :
    IsIso (X.residue (genericPoint X)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  let : IsSimpleRing (X.presheaf.stalk (genericPoint X)) :=
    inferInstanceAs (IsSimpleRing X.functionField)
  exact ⟨(X.residue (genericPoint X)).hom.injective, IsLocalRing.residue_surjective⟩

theorem mapGeneric (f : X ⟶ Y) [Surjective f] [IsIntegral X] [IsIntegral Y] :
    f (genericPoint X) = genericPoint Y := by
  apply ((genericPoint_spec Y).eq _).symm
  simpa [Set.image_univ, Set.range_eq_univ.mpr f.surjective] using
    (genericPoint_spec X).image f.continuous

theorem genericStalkIso (f : X ⟶ Y) [Surjective f] [UniversallyInjective f]
    [IsIntegral X] [IsIntegral Y] [CharZero (Y.residueField (genericPoint Y))] :
    IsIso (f.stalkMap (genericPoint X)) := by
  have : CharZero (Y.residueField (f (genericPoint X))) := by
    rw [mapGeneric f]
    infer_instance
  have := residueIso f (genericPoint X)
  have := genericResidueIso X
  have : IsIso (Y.residue (f (genericPoint X))) := by
    rw [mapGeneric f]
    exact genericResidueIso Y
  rw [← Category.comp_id (f.stalkMap (genericPoint X)),
    ← IsIso.hom_inv_id (X.residue (genericPoint X)), ← Category.assoc,
    ← Scheme.residue_residueFieldMap]
  infer_instance
end Q473Graph
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Q473Graph
variable {X Y Z S : Scheme.{u}}

theorem integral_of_finite_radicial_surjective (f : X ⟶ Y)
    [IsFinite f] [UniversallyInjective f] [Surjective f] [IsReduced X] [IsIntegral Y] :
    IsIntegral X := by
  let e : X ≃ₜ Y := (Equiv.ofBijective f ⟨f.injective, f.surjective⟩).toHomeomorphOfContinuousClosed
    f.continuous f.isClosedMap
  have : IrreducibleSpace X := e.irreducibleSpace_iff.mpr inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced X

theorem descend_addition {A : Type u} [Add A] (p : X ⟶ S)
    (point : A → {q : S ⟶ X // q ≫ p = 𝟙 S})
    (π : Z ⟶ pullback p p) [IsIso π] (third : Z ⟶ X)
    (base : third ≫ p = π ≫ pullback.snd p p ≫ p)
    (graph : ∀ a b, ∃ q : S ⟶ Z,
      q ≫ π = pullback.lift (point a).val (point b).val
        ((point a).property.trans (point b).property.symm) ∧ q ≫ third = (point (a+b)).val) :
    ∃ add : pullback p p ⟶ X, add ≫ p = pullback.snd p p ≫ p ∧
      ∀ a b, pullback.lift (point a).val (point b).val
        ((point a).property.trans (point b).property.symm) ≫ add = (point (a+b)).val := by
  refine ⟨inv π ≫ third, ?_, ?_⟩
  · simp [Category.assoc, base]
  · intro a b
    obtain ⟨q, h, hq⟩ := graph a b
    rw [← h, Category.assoc, IsIso.hom_inv_id_assoc, hq]
open TopologicalSpace
/-- Stacks 0AB1 in the integral case, with normality stated stalkwise. -/
def FiniteBirationalNormal : Prop :=
  ∀ {U V : Scheme.{u}} (f : U ⟶ V) [IsIntegral U] [IsIntegral V] [IsFinite f],
    (∀ v : V, IsIntegrallyClosed (V.presheaf.stalk v)) →
    f (genericPoint U) = genericPoint V →
    IsIso (f.stalkMap (genericPoint U)) → IsIso f

theorem graph_projection_iso (external : FiniteBirationalNormal.{u}) (f : X ⟶ Y)
    [IsProper f] [IsReduced X] [IsIntegral Y] [CharZero (Y.residueField (genericPoint Y))]
    (normal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K],
      Function.Bijective (fun g : Spec (.of K) ⟶ X ↦ g ≫ f)) : IsIso f := by
  obtain ⟨fin, rad, surj⟩ := finite_of_proper_geometric_bijective f h
  have := integral_of_finite_radicial_surjective f
  exact external f normal (mapGeneric f) (genericStalkIso f)
end Q473Graph
