import s04_979_1
import s04_979_chart_dominance

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Module KaehlerDifferential Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Q473.CE74.Elimination979
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

theorem SectionTest21.pullback979_of_chart {L : Type} [Field L] [Algebra K L] {b c r p m : ℕ}
    (test : SectionTest21 K r p m c)
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L)
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    (pass : Query.holds id test.query (algebraMap L Ω ∘ z))
    (rels : allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H)
    (real : test.Realizes H z)
    {W : Scheme.{0}} (pmap : W.PartialMap (equationTarget H))
    {A F ι : Type} [CommRing A] [Field F] [Algebra L A]
    (den : A) (j : A →+* F) (hj : Function.Injective j) (hd : den ≠ 0)
    (num : ι → A) (I : Ideal (MvPolynomial ι L)) [I.IsPrime]
    (chartRelations : I ≤ RingHom.ker (Q473.CE74.Elimination979.graph den num))
    (kernelEq : RingHom.ker ((Q473.CE74.Elimination979.fraction den j hj hd).comp
      (Q473.CE74.Elimination979.graph (L := L) den num)) = I)
    (U : TopologicalSpace.Opens pmap.domain)
    (V : TopologicalSpace.Opens (equationTarget H))
    (hne : (V : Set (equationTarget H)).Nonempty)
    (src : PrimeSpectrum (Localization.Away den) ≃ₜ U)
    (tgt : V ≃ₜ ↥(PrimeSpectrum.zeroLocus I))
    (lands : ∀ x, pmap.hom (src x).val ∈ V)
    (comm : ∀ x, (tgt ⟨pmap.hom (src x).val, lands x⟩).val =
      PrimeSpectrum.comap (Q473.CE74.Elimination979.graph (L := L) den num) x)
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
  letI : IsDominant pmap.hom :=
    chartDominant den j hj hd num I chartRelations kernelEq pmap U V hne src tgt lands comm
  exact SectionTest21.pullback979 (Ω := Ω) test H z pass rels real pmap C closed proper points maps

#print axioms SectionTest21.pullback979_of_chart
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
