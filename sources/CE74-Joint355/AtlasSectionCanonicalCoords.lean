import AtlasSectionChartData
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
theorem chart_numerator_change {L S : Type} [Field L] [Field S] [Algebra L S]
    (A : Subalgebra L S) {n : ℕ} (E : List (Formula L (Fin n)))
    (x y : Fin n → A) (hx : relations x E) (hy : relations y E)
    (N : Formula L (Fin n)) (a den : S)
    (h : a * den = (chartExpression x N : A).val) :
    ∃ d : S, a * d = (chartExpression y N : A).val := by
  by_cases ha : a = 0
  · rw [ha,zero_mul] at h
    have hx0 : chartExpression x N = 0 := Subtype.ext h.symm
    have hz : N.poly id ∈ RingHom.ker (MvPolynomial.aeval (R := L) x).toRingHom :=
      RingHom.mem_ker.mpr ((expression_aeval x N).trans hx0)
    unfold relations at hx hy
    rw [hx,← hy] at hz
    have hy0 : chartExpression y N = 0 :=
      (expression_aeval y N).symm.trans (RingHom.mem_ker.mp hz)
    exact ⟨0, by rw [hy0,mul_zero]; rfl⟩
  · exact ⟨(chartExpression y N : A).val / a, mul_div_cancel₀ _ ha⟩
noncomputable def sectionChartOfCanonical {L : Type} [Field L] [Algebra K L] {b c n r : ℕ}
    (H : Fin b → List (Formula L (Fin b))) [IsIntegral (equationTarget H)]
    (z : Fin c → L) (k : Fin b) (N : Formula K (Fin b ⊕ Fin c))
    (F : Fin r → List (Formula K (Fin n ⊕ Fin c))) (l s p q : Fin r → Fin n)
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
    (e : ℕ)
    (he : 0 < e)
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
        ∀ j, ∃ y : Fin n → (equationTarget H).functionField,
          Query.holds id (vanishes ((F j).map (specializeGraphParameter z))) y ∧
          y (l j) = (a j : (equationTarget H).functionField) ∧
          y (s j) = (a i : (equationTarget H).functionField) ∧
          y (p j) = chartFactor h t (-1,e) i ∧ y (q j) = chartFactor h t (-1,e) j) :
    SectionChartData H z k N F l s p q := by
  refine ⟨U,ne,idx,sub,i,ui,D,can,f,cover,hp,e,he,?_⟩
  letI := baseField (equationBase H)
  letI := ne
  let V := (equationCoordinates H) ⁻¹ᵁ coordOpen k
  letI : Nonempty V := ⟨⟨genericPoint (equationTarget H),ui (hp i)⟩⟩
  letI := (baseRing (equationBase H) V).toAlgebra
  let u : Fin b → Γ(equationTarget H,V) := fun j => (equationCoordinates H).app _ (coordRatio j k)
  have hu : Algebra.adjoin L (Set.range u) = ⊤ :=
    all_chart_generates (equationBase H) (equationCoordinates H) (Equiv.refl _) k
  have hr : relations u (H k) := rels k
  obtain ⟨_,rel⟩ := section_equations_image (equationBase H) V (H k) u ⟨hu,hr⟩
  dsimp only
  intro y _ hy
  obtain ⟨a,den,ha,hg⟩ := generic
  obtain ⟨d,hd⟩ := chart_numerator_change _ (H k) _ y rel hy (specializeGraphParameter z N)
    (a i : (equationTarget H).functionField) den ha
  exact ⟨a,d,hd,hg⟩
#print axioms sectionChartOfCanonical
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


