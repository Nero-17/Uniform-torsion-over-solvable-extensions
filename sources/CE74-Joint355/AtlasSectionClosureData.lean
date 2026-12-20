import AtlasSectionJoint
import AtlasSectionModel
import CommonJointAtlas
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
structure SectionClosureData {L : Type} [Field L] [Algebra K L] {b c n r : ℕ}
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L) (k : Fin b) (N : Formula K (Fin b ⊕ Fin c))
    (F : Fin r → List (Formula K (Fin n ⊕ Fin c))) (l s p q : Fin r → Fin n) where
  U : Fin r → (equationTarget H).Opens
  ne : ∀ j, Nonempty (U j)
  idx : Fin r → live (equationCoordinates H)
  sub : ∀ j, U j ≤ projectiveOpen (equationCoordinates H) (idx j)
  i : Fin r
  ui : U i ≤ (equationCoordinates H) ⁻¹ᵁ coordOpen k
  D : (equationTarget H).Modules
  can : fixedCanonical (equationBase H) D
  f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _
  cover : iSup U = ⊤
  hp : ∀ j, genericPoint (equationTarget H) ∈ U j
  e : ℕ
  he : 0 < e
  genericData :
    letI := baseField (equationBase H)
    letI := ne
    let A := fun j => imageRing (equationBase H) (U j)
    let h := fun j => pivots (equationCoordinates H) (idx j)
    let t := Classical.choose (atlas_frame_normalize_of_iso U D f hp i h)
    let V := (equationCoordinates H) ⁻¹ᵁ coordOpen k
    letI : Nonempty V := ⟨⟨genericPoint (equationTarget H),ui (hp i)⟩⟩
    ∀ x : Fin b → imageRing (equationBase H) V,
      Algebra.adjoin L (Set.range x) = ⊤ → relations x (H k) →
      ∃ (a : ∀ j, A j) (den : (equationTarget H).functionField),
        (a i : (equationTarget H).functionField) * den =
          ((chartExpression x (specializeGraphParameter z N) : imageRing (equationBase H) V) :
            (equationTarget H).functionField) ∧
        ∃ ι : (equationTarget H).functionField →ₐ[L] AlgebraicClosure (equationTarget H).functionField, ∀ j, ∃ y : Fin n → AlgebraicClosure (equationTarget H).functionField,
          Query.holds id (vanishes ((F j).map (specializeGraphParameter z))) y ∧
          y (l j) = ι (a j : (equationTarget H).functionField) ∧
          y (s j) = ι (a i : (equationTarget H).functionField) ∧
          y (p j) = ι (chartFactor h t (-1,e) i) ∧ y (q j) = ι (chartFactor h t (-1,e) j)
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

