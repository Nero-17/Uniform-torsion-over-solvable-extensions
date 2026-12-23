import AtlasSection21Real
import A979
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Module KaehlerDifferential Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
theorem SectionTest21.pullback979 {L : Type} [Field L] [Algebra K L] {b c r p m : ℕ}
    (test : SectionTest21 K r p m c)
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L)
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    (pass : Query.holds id test.query (algebraMap L Ω ∘ z))
    (rels : allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H)
    (real : test.Realizes H z)
    {W : Scheme.{0}} (pmap : W.PartialMap (equationTarget H)) [IsDominant pmap.hom]
    (C : Set (equationTarget H)) (closed : IsClosed C) (proper : C ≠ Set.univ)
    (points : Set W)
    (maps : ∀ x : pmap.domain, pmap.domain.ι x ∈ points → pmap.hom x ∈ C) :
    ∃ (k : Fin b) (D : SectionChartData H z k (.coeff 1)
      (fun _ : Fin r => sectionFour19 K c) (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3)),
    (let V := (equationCoordinates H) ⁻¹ᵁ coordOpen k
     letI : Nonempty V := ⟨⟨genericPoint (equationTarget H), D.ui (D.hp D.i)⟩⟩
     letI := baseField (equationBase H)
     letI := D.ne
     ∀ x : Fin b → imageRing (equationBase H) V,
       Algebra.adjoin L (Set.range x) = ⊤ → relations x (H k) →
       ∃ a : ∀ j, imageRing (equationBase H) (D.U j),
         (a D.i : (equationTarget H).functionField) ≠ 0) ∧
    ∃ Z : Set W, IsClosed Z ∧ Z ≠ Set.univ ∧ points ⊆ Z ∧
      (Set.range pmap.domain.ι)ᶜ ⊆ Z := by
  obtain ⟨k, ⟨D⟩⟩ := test.charts (Ω := Ω) H z pass rels real
  refine ⟨k, D, ?_, ce979_exceptional_pullback pmap C closed proper points maps⟩
  let V := (equationCoordinates H) ⁻¹ᵁ coordOpen k
  letI : Nonempty V := ⟨⟨genericPoint (equationTarget H), D.ui (D.hp D.i)⟩⟩
  letI := baseField (equationBase H)
  letI := D.ne
  dsimp only
  intro x full rel
  obtain ⟨a, den, ha, _⟩ := D.genericData x full rel
  refine ⟨a, ?_⟩
  intro hz
  rw [hz, zero_mul] at ha
  simp [specializeGraphParameter, chartExpression] at ha
  apply (zero_ne_one : (0 : (equationTarget H).functionField) ≠ 1)
  refine ha.trans ?_
  exact congrArg (fun a : imageRing (equationBase H) V =>
    (a : (equationTarget H).functionField))
    (map_one (algebraMap L (imageRing (equationBase H) V)))
#print axioms SectionTest21.pullback979
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
