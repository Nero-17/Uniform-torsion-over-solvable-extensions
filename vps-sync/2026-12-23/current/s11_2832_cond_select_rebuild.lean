import s11_2832_geo_tuple
import s11_2832_geo_pull
import s11_2832_geo_fiber
import s11_b2832_2_conditional

namespace Q473.CondSelectRebuild2832
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
open Q473.Dominant2832
open BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 6000
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k I : Type} [Field k] [Fintype I]
  {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

theorem scalar_agreement (p : Y ⟶ Spec (CommRingCat.of k)) :
    baseField p = scalars p := by
  unfold baseField baseRing scalars
  have hid : Y.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op = 𝟙 _ :=
    Y.presheaf.map_id _
  rw [hid, Category.comp_id]
  rfl

theorem coordinates_generate (p : Y ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ projective I)
    [IsClosedImmersion (prod.lift p g)] (l : live g) :
    letI := scalars p
    IntermediateField.adjoin k (Set.range (genericRatios g l)) = ⊤ := by
  let e := (Fintype.equivFin I).symm
  have ht := projective_field_generated p g e l
  have hr : Set.range (fun i => genericRatios g l (e i)) = Set.range (genericRatios g l) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, by simp⟩
  rw [scalar_agreement p, hr] at ht
  exact ht

theorem image_finite_type (p : Y ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ projective I)
    [IsClosedImmersion (prod.lift p g)] : LocallyOfFiniteType p := by
  classical
  refine HasRingHomProperty.of_iSup_eq_top (P := @LocallyOfFiniteType) (f := p)
    (fun i : live g => ⟨projectiveOpen g i, projective_affine g p i⟩)
    (projective_cover g) ?_
  intro i
  letI := (baseRing p (projectiveOpen g i)).toAlgebra
  have hf : Algebra.FiniteType k Γ(Y, projectiveOpen g i) :=
    ⟨Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, projective_generates p g i⟩⟩
  exact RingHom.FiniteType.of_comp_finiteType
    (f := (Scheme.ΓSpecIso (.of k)).inv.hom)
    (g := (p.appLE ⊤ (projectiveOpen g i) le_top).hom)
    (RingHom.finiteType_algebraMap.mpr hf)

theorem choose_coordinates (p : Y ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ projective I)
    [IsClosedImmersion (prod.lift p g)] (l : live g)
    (n : ℕ) (dim : topologicalKrullDim Y = n)
    {F : Type} [Field F] [Algebra k F] :
    letI := scalars p
    ∀ E : Y.functionField →ₐ[k] F, ∃ a : Fin n → I,
      AlgebraicIndependent k (fun i => E (genericRatios g l (a i))) := by
  letI := scalars p
  intro E
  letI : LocallyOfFiniteType p := image_finite_type p g
  have hd := function_field_dimension p
  rw [scalar_agreement p] at hd
  obtain ⟨r, hr, ht⟩ := hd
  have eq : r = n := by exact_mod_cast hr.symm.trans dim
  subst r
  have hg : IntermediateField.adjoin k
      (Set.range fun i => genericRatios g l i / (1 : Y.functionField)) = ⊤ := by
    simpa only [div_one] using coordinates_generate p g l
  obtain ⟨_, a, ha⟩ := independent_ratios_2832 (genericRatios g l) 1 one_ne_zero E n hg ht
  exact ⟨a, by simpa only [map_one, div_one] using ha⟩

variable [CharZero k]

def comparisonAt (D : X.Modules) (n m : ℕ) (A : Algebra k X.functionField) : Prop :=
  letI := A
  ∃ e : stalkSpace (linePower D m) (genericPoint X) ≃ₗ[X.functionField]
      PluriForm k X.functionField n m,
    ∀ s : Γ(linePower D m,⊤), s ≠ 0 → e (genericValue (linePower D m) s) ≠ 0

theorem select_same (π : X ⟶ Spec (CommRingCat.of k)) [Smooth π]
    (D : X.Modules) (hD : fixedCanonical π D) (n m : ℕ) (_hm : 0 < m)
    (dim : topologicalKrullDim X = n)
    (p : Y ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ projective I)
    [IsClosedImmersion (prod.lift p g)] (ydim : topologicalKrullDim Y = n) :
    let M := linePower D m
    letI := globalScalars π M
    letI := scalars π
    letI := scalars p
    ∀ (b : Module.Basis I k Γ(M,⊤)) (j : I) (l : live g), l.val = j →
    ∀ E : Y.functionField →ₐ[k] X.functionField,
      (∀ i, genericValue M (b i) = E (genericRatios g l i) • genericValue M (b j)) →
      ∃ (a : Fin n → I) (s : Fin (n+1) → Γ(M,⊤))
        (e : stalkSpace M (genericPoint X) ≃ₗ[X.functionField] PluriForm k X.functionField n m)
        (ω : Fin (n+1) → PluriForm k X.functionField n m),
        l.val = j ∧ s 0 = b j ∧ (∀ i : Fin n, s i.succ = b (a i)) ∧
        e (genericValue M (b j)) ≠ 0 ∧
        AlgebraicIndependent k (fun i => E (genericRatios g l (a i))) ∧
        (∀ t, ω t = e (genericValue M (s t))) ∧
        ω 0 = e (genericValue M (b j)) ∧
        (∀ i : Fin n, ω i.succ = e (genericValue M (b (a i)))) ∧
        (∀ i : Fin n, ω i.succ = E (genericRatios g l (a i)) • ω 0) ∧
        IndependentRatios k n m ω := by
  intro M
  letI := globalScalars π M
  letI := scalars π
  letI := scalars p
  intro b j l hj E he
  have hc₀ : comparisonAt D n m (baseField π) :=
    GeoFiber2832.compare_fixed π D hD n m dim
  have hc : comparisonAt D n m (scalars π) :=
    (congrArg (comparisonAt (k := k) D n m) (scalar_agreement π)).mp hc₀
  unfold comparisonAt at hc
  obtain ⟨e, hne⟩ := hc
  obtain ⟨a, ha⟩ := choose_coordinates p g l n ydim E
  let s : Fin (n+1) → Γ(M,⊤) := Fin.cons (b j) (fun i : Fin n => b (a i))
  have hs : s 0 = b j := by simp [s]
  have ht (i : Fin n) : s i.succ = b (a i) := by simp [s]
  let ω : Fin (n+1) → PluriForm k X.functionField n m := fun t => e (genericValue M (s t))
  have h0 : ω 0 = e (genericValue M (b j)) := by simp only [ω, hs]
  have hsucc (i : Fin n) : ω i.succ = e (genericValue M (b (a i))) := by
    simp only [ω, ht]
  have hmul (i : Fin n) : ω i.succ = E (genericRatios g l (a i)) • ω 0 := by
    rw [hsucc, h0, he (a i), map_smul]
  have hn := hne (b j) (b.ne_zero j)
  exact ⟨a, s, e, ω, hj, hs, ht, hn, ha, fun _ => rfl, h0, hsucc, hmul,
    by rw [h0]; exact hn, (fun i => E (genericRatios g l (a i))), ha, hmul⟩

end
#print axioms scalar_agreement
#print axioms coordinates_generate
#print axioms image_finite_type
#print axioms choose_coordinates
#print axioms comparisonAt
#print axioms select_same
end Q473.CondSelectRebuild2832

