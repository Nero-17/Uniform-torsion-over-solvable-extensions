import AtlasSection21Atlas
import AtlasSection21LocalBasis
import AtlasSection21Preserve
import AtlasSection21Glue
import AtlasSection21Coefficients
import AtlasSection21Cross
import AtlasSectionDataByFrame19
import AtlasSectionEquations
import AtlasSectionDataByQuery19
import AtlasSectionFrameRealize19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Module KaehlerDifferential Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
theorem sectionDataComplex21 {b c r : ℕ}
    {p : ℕ}
    (E : Fin r → List (Formula K (Fin p ⊕ Fin c)))
    (P Q W : Fin r → Formula K (Fin p ⊕ Fin c))
    (H : Fin b → List (Formula ℂ (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → ℂ) (k : Fin b) (N : Formula K (Fin b ⊕ Fin c))
    (m : ℕ) (f : Fin r → Fin m → Fin p)
    [IsProper (equationBase H)] [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))]
    (rels : allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H)
    (U : Fin r → (equationTarget H).Opens)
    (ne : ∀ j, Nonempty (U j))
    (idx : Fin r → live (equationCoordinates H))
    (sub : ∀ j, U j ≤ projectiveOpen (equationCoordinates H) (idx j))
    (i : Fin r)
    (ui : U i ≤ (equationCoordinates H) ⁻¹ᵁ coordOpen k)
    (L₀ : (equationTarget H).Modules) (can : fixedCanonical (equationBase H) L₀)
    (dim : topologicalKrullDim (equationTarget H) = m)
    (av : ∀ j, IsAffineOpen (U j))
    (aw : ∀ j l, IsAffineOpen (U j ⊓ U l))
    (cover : iSup U = ⊤)
    (hp : ∀ j, genericPoint (equationTarget H) ∈ U j)
    (e : ℕ) (he : 0 < e)
    :
    letI := ne
    letI := baseField (equationBase H)
    letI : ∀ j, Algebra ℂ Γ(equationTarget H,U j) := fun j => (baseRing (equationBase H) (U j)).toAlgebra
    letI : ∀ j, IsScalarTower ℂ Γ(equationTarget H,U j) (equationTarget H).functionField :=
      fun j => affine_base_tower (equationBase H)
    letI : ∀ j, IsFractionRing Γ(equationTarget H,U j) (equationTarget H).functionField :=
      fun j => functionField_isFractionRing_of_isAffineOpen _ _ (av j)
    ∀ (x : ∀ j, Fin p → Γ(equationTarget H,U j)),
      (∀ j, Algebra.adjoin ℂ (Set.range (x j)) = ⊤) →
      (∀ j, relations (x j) ((E j).map (specializeGraphParameter z))) →
      ∀ (D₀ : ∀ j, Module.Basis (Fin m) Γ(equationTarget H,U j)
          (KaehlerDifferential ℂ Γ(equationTarget H,U j)))
        (a : Fin r → (equationTarget H).functionField),
      (∀ j l, D₀ j l = D ℂ Γ(equationTarget H,U j) (x j (f j l))) →
      let d := fun j => overlapBasis (equationTarget H).functionField
        (nonZeroDivisors Γ(equationTarget H,U j)) (D₀ j)
      let y := fun j t => imageEquiv (equationBase H) (U j) (x j t)
      let h := fun j => pivots (equationCoordinates H) (idx j)
      (∀ j, a j * ((chartExpression (y j) (specializeGraphParameter z (Q j)) : imageRing (equationBase H) (U j)) : (equationTarget H).functionField) =
        ((chartExpression (y j) (specializeGraphParameter z (P j)) : imageRing (equationBase H) (U j)) : (equationTarget H).functionField)) →
      (∀ j, chartExpression (x j) (specializeGraphParameter z (Q j)) *
        chartExpression (x j) (specializeGraphParameter z (W j)) = 1) →
      (∀ j, chartExpression (x j) (specializeGraphParameter z (P j)) ≠ 0) →
      ∀ (base : Module.Basis (Fin m) (equationTarget H).functionField
          (KaehlerDifferential ℂ (equationTarget H).functionField))
        (s : (equationTarget H).functionField),
      (∀ j, a j = s * ((d j).det base)^e / (h j : (equationTarget H).functionField)) →
      ∃ (n : ℕ) (u : Fin n → ℂ),
      Nonempty (SectionChartData H (Fin.append z u) k (N.relabel (Sum.map id (Fin.castAdd n)))
        (fun _ : Fin r => sectionFour19 K (c+n))
        (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3)) := by
  letI := ne
  letI := baseField (equationBase H)
  letI : ∀ j, Algebra ℂ Γ(equationTarget H,U j) := fun j => (baseRing (equationBase H) (U j)).toAlgebra
  letI : ∀ j, IsScalarTower ℂ Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => affine_base_tower (equationBase H)
  letI : ∀ j, IsFractionRing Γ(equationTarget H,U j) (equationTarget H).functionField :=
    fun j => functionField_isFractionRing_of_isAffineOpen _ _ (av j)
  intro x full rel D₀ a hd d y h coeff unit nz base s val
  obtain ⟨n,u,V,A,B,pass⟩ := section_atlas_test21 (fun j => Γ(equationTarget H,U j)) x full z E rel f D₀ hd P Q W unit nz
  let g : Fin p ⊕ Fin c → Fin p ⊕ Fin (c+n) := Sum.map id (Fin.castAdd n)
  let G := fun j => (E j).map (fun v => v.relabel g)
  refine ⟨n,u,sectionDataByLocalBasis21 (Ω := ℂ) G (fun j => (P j).relabel g)
    (fun j => (Q j).relabel g) (fun j => (W j).relabel g) H (Fin.append z u) k _
    m f V B A pass rels U ne idx sub i ui L₀ can dim av aw cover hp e he x full ?_ D₀ a hd ?_
    (basis_glue21 d base h a e i s val)⟩
  · intro j
    simpa only [G,g,section_specialize_list_append21] using rel j
  · intro j
    simpa only [g,section_specialize_append21] using coeff j
#print axioms sectionDataComplex21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

