import Q473Plus.Effect.LiveIndices
import Q473Plus.Effect.PresentedAssignment
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
noncomputable section
variable {K : Type} [Field K] {n : ℕ}

abbrev targetAmbient (K : Type) [Field K] (n : ℕ) :=
  Spec (CommRingCat.of K) ⨯ projective (Fin n)
abbrev ambientProjection (K : Type) [Field K] (n : ℕ) :
    targetAmbient K n ⟶ projective (Fin n) := prod.snd
abbrev ambientBase (K : Type) [Field K] (n : ℕ) :
    targetAmbient K n ⟶ Spec (CommRingCat.of K) := prod.fst
abbrev ambientPatch (K : Type) [Field K] (i : Fin n) :=
  ambientProjection K n ⁻¹ᵁ coordOpen i

def ambientEquation (i : Fin n) (p : Formula K (Fin n)) :
    Γ(targetAmbient K n,ambientPatch K i) :=
  letI := (baseRing (ambientBase K n) (ambientPatch K i)).toAlgebra
  chartExpression (fun j => (ambientProjection K n).app _ (coordRatio j i)) p

variable (E : Fin n → List (Formula K (Fin n)))

def targetBad : (targetAmbient K n).Opens :=
  ⨆ i, ⨆ p ∈ E i, (targetAmbient K n).basicOpen (ambientEquation i p)

def targetSupport : TopologicalSpace.Closeds (targetAmbient K n) :=
  ⟨(targetBad E : Set (targetAmbient K n))ᶜ,(targetBad E).isOpen.isClosed_compl⟩

abbrev targetSheaf := Scheme.IdealSheafData.vanishingIdeal (targetSupport E)
abbrev equationTarget := (targetSheaf E).subscheme
abbrev targetInclusion : equationTarget E ⟶ targetAmbient K n := (targetSheaf E).subschemeι
abbrev equationBase : equationTarget E ⟶ Spec (CommRingCat.of K) :=
  targetInclusion E ≫ ambientBase K n
abbrev equationCoordinates : equationTarget E ⟶ projective (Fin n) :=
  targetInclusion E ≫ ambientProjection K n

theorem target_lift_eq : prod.lift (equationBase E) (equationCoordinates E) = targetInclusion E := by
  ext <;> simp [equationBase,equationCoordinates,ambientBase,ambientProjection]

theorem target_closed : IsClosedImmersion (prod.lift (equationBase E) (equationCoordinates E)) := by
  rw [target_lift_eq]
  infer_instance

theorem target_mem_support (x : targetAmbient K n) :
    x ∈ targetSupport E ↔ ∀ i, ∀ p ∈ E i, x ∉ (targetAmbient K n).basicOpen (ambientEquation i p) := by
  change x ∉ targetBad E ↔ _
  simp only [targetBad,TopologicalSpace.Opens.mem_iSup,not_exists,not_and]
end
end Q473Plus.Effect.Payload
