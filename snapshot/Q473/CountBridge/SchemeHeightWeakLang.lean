import Q473.CountBridge.SchemeHeightDirect
import Q473.CountBridge.HomogeneousModels
import Q473.CountBridge.ControlledWeil
import Q473.CountBridge.PieceModel

/-! The homogeneous model argument applied directly to smooth projective
targets; no separate finite-dimensionality of pluricanonical spaces. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473.Height
namespace Q473.CountBridge
set_option backward.isDefEq.respectTransparency.types false

inductive ProjectiveGeneralTypeTarget : ∀ (S X : Scheme.{0}), (X ⟶ S) → Prop where
  | of_model {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    (x : X ⟶ ptSpec k) (g : SmoothGeneralType x) (hp : ClosedProjective x) :
      ProjectiveGeneralTypeTarget _ X x

theorem langFor_projective_general_type
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (models : HomogeneousModels) (hilbert : ProjectiveHyperplaneTheorems) :
    LangFor ProjectiveGeneralTypeTarget := by
  intro S X x h
  cases h with
  | @of_model k _ _ X x g hp =>
    obtain ⟨D, df, dn, I, grading, z, e, hI, scalars, he, gz⟩ := models x g hp
    let : Fintype D := df
    let : Nonempty D := dn
    let : GradedRing (quotientPieces I) := grading
    let : IsIntegral _ := gz.integral
    exact fun dense => not_dense_quotient_of_hilbert I external hilbert z hI scalars gz
      ((dense_sections_iso x z e he).mp dense)

theorem weakLang_of_hilbert
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (models : HomogeneousModels) (hilbert : ProjectiveHyperplaneTheorems) : WeakLang := by
  intro k _ _ X x _ hp g
  exact langFor_projective_general_type external models hilbert x (.of_model x g hp)

variable {k : Type} [Field k] [NumberField k] {X B : Scheme.{0}}
    {x : X ⟶ B} {β : B ⟶ ptSpec k}

theorem ProjectiveSpread.directPowerMap {n : ℕ} (M : ProjectiveSpread (base x n ≫ β)) :
    Nonempty (PowerMap x β ProjectiveGeneralTypeTarget) := by
  let := M.ring
  let := M.domain
  let := M.alg
  let := M.finiteType
  apply powerMap_of_open_spread n (fun _ : Unit => M.a) (fun _ => M.ne) M.z M.i
    M.openImm M.p M.commutes M.V M.openImage M.image M.W M.openBase M.nonempty M.meets
  intro L _ _ _ φ hφ
  let : NumberField L := NumberField.of_module_finite k L
  obtain ⟨g, hp⟩ := M.fibers L φ (hφ ())
  let : IsIntegral _ := g.integral
  exact ⟨inferInstance, .of_model _ g hp⟩

theorem power_into_projective_general_type
    (ab : AbramovichInput k) (sp : GeometricSpread k) :
    FiberPowerInput k generalTypeTest ProjectiveGeneralTypeTarget := by
  intro U T f t hu ht hs hi e he hr hg h
  let : IsIntegral T := genericBase_integral t
  have F := genericFiber_properties f t e he h
  have hgt : GeneralType (pullback.snd f (geometricGenericPoint T)) :=
    F.eligible F.integral F.locallyFiniteType F.quasiCompact F.separated F.positive
  obtain ⟨n, alg, hcomplex⟩ := ab U T f t hu ht hs hi e he hr hg hgt
  have : Smooth f := SmoothOfRelativeDimension.smooth e f
  obtain ⟨M⟩ := sp _ (base f n ≫ t) inferInstance inferInstance inferInstance hcomplex
  exact M.directPowerMap

theorem bounded_degree_of_projective_general_type
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (models : HomogeneousModels) (hilbert : ProjectiveHyperplaneTheorems)
    (ab : AbramovichInput k) (sp : GeometricSpread k) (split : GeometricSplitting k)
    (y : X ⟶ ptSpec k) (D : ℕ) (weil : HasControlledWeilModels y D generalTypeTest) :
    ∃ C : ℕ, ∀ (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L],
      Module.finrank k L ≤ D → PointBound (FieldPoints y L) C :=
  bounded_degree_of_geometry y D weil.eligible
    (split.stratifications (power_into_projective_general_type ab sp))
    (langFor_projective_general_type external models hilbert)

end Q473.CountBridge
