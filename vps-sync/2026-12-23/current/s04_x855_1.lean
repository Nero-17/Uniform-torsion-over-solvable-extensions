import AtlasSourceRestrictedGeneralType
import SearchAbsolute
import Q473Plus.Effect.GeometricException

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Q473Plus.Effect.FiniteProof

set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 5000

/-- The qualitative use needs only the Zariski closure of the rational
point image. No effective arithmetic input occurs in either implication. -/
theorem qualitative855 {E : Type} [Field E] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of E)) :
    ¬ Dense {x : X | ∃ y : Spec (CommRingCat.of E) ⟶ X,
      y ≫ π = 𝟙 _ ∧ y (IsLocalRing.closedPoint E) = x} ↔
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ y : Spec (CommRingCat.of E) ⟶ X, y ≫ π = 𝟙 _ →
        y (IsLocalRing.closedPoint E) ∈ Z := by
  let S : Set X := {x | ∃ y : Spec (CommRingCat.of E) ⟶ X,
      y ≫ π = 𝟙 _ ∧ y (IsLocalRing.closedPoint E) = x}
  constructor
  · intro h
    refine ⟨closure S, isClosed_closure, ?_, fun y hy => subset_closure ⟨y, hy, rfl⟩⟩
    intro e
    apply h
    intro x
    change x ∈ closure S
    rw [e]
    exact Set.mem_univ _
  · rintro ⟨Z, hc, hp, all⟩ dense
    have sub : S ⊆ Z := by
      rintro _ ⟨y, hy, rfl⟩
      exact all y hy
    exact hp (Set.eq_univ_of_forall fun x => closure_minimal sub hc (dense x))

/-- On the retained smooth projective model the general type certificate
comes from the original geometric fibre, before any arithmetic invocation.
The accepted polynomial code describes the same extension E used by the cut. -/
theorem modelInput855 {K E : Type} [Field K] [NumberField K] [Field E]
    [Algebra K E] [FiniteDimensional K E]
    (A : GeometricFamily K) (gt : A.FibreAt E)
    {M D : Scheme.{0}} (q : M ⟶ A.B) (d : D ⟶ A.B)
    (i : D ⟶ A.X) (j : D ⟶ M) [IsOpenImmersion i] [IsOpenImmersion j]
    (e : i ≫ A.π = d) (h : j ≫ q = d) (U : A.B.Opens)
    [Surjective (pullback.snd d U.ι)]
    [Smooth (pullback.snd q U.ι)] [IsProper (pullback.snd q U.ι)]
    [GeometricallyIntegral (pullback.snd q U.ι)]
    (b : Spec (CommRingCat.of E) ⟶ U.toScheme)
    {I : Type} [Fintype I] (g : pullback (pullback.snd q U.ι) b ⟶ projective I)
    [IsClosedImmersion (prod.lift (pullback.snd (pullback.snd q U.ι) b) g)]
    (n : ℕ) (hn : 0 < n) (dim : topologicalKrullDim ↥(pullback (pullback.snd q U.ι) b) = n)
    (empty : emptyLogReference (pullback.snd (pullback.snd q U.ι) b))
    (solvers : primeSolverReference) (refs : SchemeReferences) (ext : NormalizedExtension) :
    letI : NumberField E := NumberField.of_module_finite K E
    let π := pullback.snd (pullback.snd q U.ι) b
    ∃ code, absoluteAccept code = true ∧
      Nonempty (AdjoinRoot (absoluteRational code) ≃ₐ[ℚ] E) ∧
      ∃ Z : Set ↥(pullback (pullback.snd q U.ι) b), IsClosed Z ∧ Z ≠ Set.univ ∧
        ∀ y : Spec (CommRingCat.of E) ⟶ pullback (pullback.snd q U.ι) b,
          y ≫ π = 𝟙 _ → y (IsLocalRing.closedPoint E) ∈ Z := by
  letI : NumberField E := NumberField.of_module_finite K E
  letI : IsIntegral (pullback (pullback.snd q U.ι) b) :=
    GeometricallyIntegral.geometrically_isIntegral (f := pullback.snd q U.ι) _ _ _
      (.of_hasPullback _ _)
  obtain ⟨code, accepted, present⟩ := absoluteNumberField_hit E
  obtain ⟨ω, can, big⟩ := sourceRestrictedGeneralType A gt q d i j e h U b g n hn dim
  obtain ⟨_, _, _, _, Z, closed, missing, all⟩ :=
    geometric_exception (pullback.snd (pullback.snd q U.ι) b) g
      (Fintype.equivFin I).symm ω can empty solvers refs hn dim big ext
  exact ⟨code, accepted, present, Z, closed,
    fun hz => missing (by rw [hz]; exact Set.mem_univ _), all⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
#print axioms Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.qualitative855
#print axioms Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.modelInput855
