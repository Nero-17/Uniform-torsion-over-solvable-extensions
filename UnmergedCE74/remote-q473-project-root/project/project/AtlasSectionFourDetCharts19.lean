import AtlasSectionFrameDetCross19
import AtlasSectionFourCharts19
import AtlasSectionCanonicalCoords
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
noncomputable def sectionFourDetCharts19 {L : Type} [Field L] [Algebra K L] {b c r : ℕ}
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L) (k : Fin b) (N : Formula K (Fin b ⊕ Fin c))
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]
    (rels : allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H)
    (U : Fin r → (equationTarget H).Opens)
    (ne : ∀ j, Nonempty (U j))
    (idx : Fin r → live (equationCoordinates H))
    (sub : ∀ j, U j ≤ projectiveOpen (equationCoordinates H) (idx j))
    (i : Fin r)
    (ui : U i ≤ (equationCoordinates H) ⁻¹ᵁ coordOpen k)
    (D : (equationTarget H).Modules)
    (can : fixedCanonical (equationBase H) D)
    (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (cover : iSup U = ⊤)
    (hp : ∀ j, genericPoint (equationTarget H) ∈ U j)
    (e : ℕ) (he : 0 < e)
    (generic :
    letI := baseField (equationBase H)
    letI := ne
    let A := fun j => imageRing (equationBase H) (U j)
    let h := fun j => pivots (equationCoordinates H) (idx j)
    let t := Classical.choose (atlas_frame_normalize_of_iso U D f hp i h)
    let V := (equationCoordinates H) ⁻¹ᵁ coordOpen k
    letI : Nonempty V := ⟨⟨genericPoint (equationTarget H),ui (hp i)⟩⟩
    letI := (baseRing (equationBase H) V).toAlgebra
    let x := fun j : Fin b => imageEquiv (equationBase H) V ((equationCoordinates H).app _ (coordRatio j k))
    ∃ (a : ∀ j, A j) (den : (equationTarget H).functionField),
      (a i : (equationTarget H).functionField) * den =
        ((chartExpression x (specializeGraphParameter z N) : imageRing (equationBase H) V) :
          (equationTarget H).functionField) ∧
      let ω := fun j => D.presheaf.germ _ _ (hp j) (frameOfIso D (U j) (f j))
      ∃ δ : Fin r → (equationTarget H).functionField,
        (∀ j, ω j = δ j • ω i) ∧
        ∀ j, (a j : (equationTarget H).functionField) * (h j : (equationTarget H).functionField) *
          δ j ^ e = (a i : (equationTarget H).functionField) * (h i : (equationTarget H).functionField)) :
    SectionChartData H z k N (fun _ : Fin r => sectionFour19 K c)
      (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3) := by
  refine sectionFourCharts19 H z k N rels U ne idx sub i ui D can f cover hp e he ?_
  letI := baseField (equationBase H)
  letI := ne
  let h := fun j => pivots (equationCoordinates H) (idx j)
  let t := Classical.choose (atlas_frame_normalize_of_iso U D f hp i h)
  let ω := fun j => D.presheaf.germ _ _ (hp j) (frameOfIso D (U j) (f j))
  obtain ⟨a,den,ha,δ,shift,glue⟩ := generic
  have hn : ω i ≠ 0 := frame_germ_ne _ _ _ _
  refine ⟨a,den,ha,?_⟩
  have norm : ∀ j, (t i : (equationTarget H).functionField) • ω i =
      (t j : (equationTarget H).functionField) • ω j := by
    intro j
    have val (l : Fin r) : chartFactor h t (0,1) l = (t l : (equationTarget H).functionField) := by
      simp [chartFactor]
    rw [← val i, ← val j]
    exact Classical.choose_spec (atlas_frame_normalize_of_iso U D f hp i h) i j
  exact frame_det_cross19 h t (fun j => (a j : (equationTarget H).functionField))
    δ i e ω hn norm shift glue
#print axioms sectionFourDetCharts19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
