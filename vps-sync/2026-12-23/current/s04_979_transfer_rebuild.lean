import AtlasSection21Real
import AtlasSectionFour19
import A979
import s04_979_chart_dominance

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Module KaehlerDifferential Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Q473.CE74.Elimination979
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

theorem SectionTest21.transfer979_rebuild {L : Type} [Field L] [Algebra K L] {b c r p m : ℕ}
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
     let h := fun j => pivots (equationCoordinates H) (D.idx j)
     let t := Classical.choose (atlas_frame_normalize_of_iso D.U D.D D.f D.hp D.i h)
     ∀ x : Fin b → imageRing (equationBase H) V,
       Algebra.adjoin L (Set.range x) = ⊤ → relations x (H k) →
       ∃ a : ∀ j, imageRing (equationBase H) (D.U j),
         (a D.i : (equationTarget H).functionField) ≠ 0 ∧
         ∀ j, (a j : (equationTarget H).functionField) * chartFactor h t (-1,D.e) D.i =
           (a D.i : (equationTarget H).functionField) * chartFactor h t (-1,D.e) j) ∧
    ∃ Z : Set W, IsClosed Z ∧ Z ≠ Set.univ ∧ points ⊆ Z ∧
      (Set.range pmap.domain.ι)ᶜ ⊆ Z := by
  obtain ⟨k, ⟨D⟩⟩ := test.charts (Ω := Ω) H z pass rels real
  refine ⟨k, D, ?_, ?_⟩
  · let B := (equationCoordinates H) ⁻¹ᵁ coordOpen k
    letI : Nonempty B := ⟨⟨genericPoint (equationTarget H), D.ui (D.hp D.i)⟩⟩
    letI := baseField (equationBase H)
    letI := D.ne
    dsimp only
    intro x full rel
    obtain ⟨a, d, hd₁, data⟩ := D.genericData x full rel
    refine ⟨a, ?_, ?_⟩
    · intro hz
      rw [hz, zero_mul] at hd₁
      simp [specializeGraphParameter, chartExpression] at hd₁
      apply (zero_ne_one : (0 : (equationTarget H).functionField) ≠ 1)
      refine hd₁.trans ?_
      exact congrArg (fun w : imageRing (equationBase H) B =>
        (w : (equationTarget H).functionField))
        (map_one (algebraMap L (imageRing (equationBase H) B)))
    · intro l
      obtain ⟨y, hy, h0, h1, h2, h3⟩ := data l
      have cross := (sectionFour19_iff (K := K) z y).mp hy
      exact (congrArg₂ (· * ·) h0 h2).symm.trans
        (cross.trans (congrArg₂ (· * ·) h1 h3))
  · letI : IsDominant pmap.hom :=
      chartDominant den j hj hd num I chartRelations kernelEq pmap U V hne src tgt lands comm
    exact ce979_exceptional_pullback pmap C closed proper points maps

#print axioms SectionTest21.transfer979_rebuild
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
