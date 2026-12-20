import AtlasSectionNegative
import CommonPositiveHit
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Q473Plus.Effect.FiniteProof
variable {K L T Ω : Type} [Field K] [Field L] [DecidableEq L] [Encodable L] [Field T] [Field Ω] [Algebra L Ω]
  [Algebra K L] [Algebra K Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
  [Algebra L T] [IsAlgClosed T]
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4200
theorem negative_of_equation_atlas
    {b : ℕ} (H : Fin b → List (Formula L (Fin b))) (dim : ℕ)
    [IsIntegral (equationTarget H)]
    (solve : Query L Empty → Bool) (ref : SimmonsTowsner Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (ticket : ℕ) (pass : equationAtlasCheck solve H ticket = true)
    {J : Type} (U : J → (equationTarget H).Opens) [∀ j, Nonempty (U j)]
    (idx : J → live (equationCoordinates H)) (sub : ∀ j, U j ≤ projectiveOpen (equationCoordinates H) (idx j)) (i : J) {l : ℕ}
    (d : Fin l ≃ live (equationCoordinates H)) (D : (equationTarget H).Modules) (can : fixedCanonical (equationBase H) D)
    (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (cover : iSup U = ⊤) (hp : ∀ i, genericPoint (equationTarget H) ∈ U i)

    (e : ℕ) (he : 0 < e) {n : ℕ} (overlap : J → Query L (Fin n))
    (left right fi fj : J → Fin n)
    (passed : ∀ j, Query.holds id (sectionGlueSingle (overlap j) (left j)
      (right j) (fi j) (fj j)) (Fin.elim0 : Fin 0 → Ω))
    {m c : ℕ} (z : Fin c → L)
    (E : List (Formula K (Fin m ⊕ Fin c))) (w : Formula K (Fin m ⊕ Fin c))
    (hit : Query.holds id (sectionPointQuery E w) (algebraMap L Ω ∘ z))
    (data : letI := baseField (equationBase H)
            let A := fun k => imageRing (equationBase H) (U k)
            let h := fun k => pivots (equationCoordinates H) (idx k)
            let t := Classical.choose (atlas_frame_normalize_of_iso U D f hp i h)
            ∃ (a : ∀ j, A j) (x : Fin m → A i) (ι : (equationTarget H).functionField →ₐ[L] T),
                Algebra.adjoin L (Set.range x) = ⊤ ∧ relations x (E.map (specializeGraphParameter z)) ∧
                a i = chartExpression x (specializeGraphParameter z w) ∧
                ∀ j, ∃ y : Fin n → T, Query.holds id (overlap j) y ∧
                  y (left j) = ι (a j : (equationTarget H).functionField) ∧ y (right j) = ι (a i : (equationTarget H).functionField) ∧
                  y (fi j) = ι (chartFactor h t (-1,e) i) ∧ y (fj j) = ι (chartFactor h t (-1,e) j)) :
    NegativeSectionProof (equationBase H) dim := by
  obtain ⟨integ,sm,prop,closed,rels⟩ := equation_atlas_checked solve ref correct H ticket pass
  exact negative_of_fixed_local_sections (T := T) (Ω := Ω) (equationBase H) dim U
    (equationCoordinates H) idx sub i d D can f cover hp e he overlap left right fi fj passed
    z E w hit data
#print axioms negative_of_equation_atlas
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


