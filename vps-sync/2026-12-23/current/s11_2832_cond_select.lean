import s11_2832_geo_pull
import s11_2832_geo_fiber
import s11_2832_ray_prime
import s11_b2832_2_conditional

namespace Q473.CondSelect2832
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
open Q473.Dominant2832
open BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5000

variable {k I : Type} [Field k] [Fintype I] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

private theorem align (π : X ⟶ Spec (CommRingCat.of k)) :
    baseField π = scalars π := by
  unfold baseField baseRing scalars
  have hid : X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ :=
    X.presheaf.map_id _
  rw [hid, Category.comp_id]
  rfl

private theorem image_ft (p : Y ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ projective I)
    [IsClosedImmersion (prod.lift p g)] : LocallyOfFiniteType p := by
  classical
  refine HasRingHomProperty.of_iSup_eq_top (P := @LocallyOfFiniteType)
    (fun i => ⟨projectiveOpen g i, projective_affine g p i⟩) (projective_cover g) fun i => ?_
  rw [← RingHom.finiteType_respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of k)).inv]
  letI := (baseRing p (projectiveOpen g i)).toAlgebra
  have ft : Algebra.FiniteType k Γ(Y, projectiveOpen g i) :=
    ⟨⟨(Set.finite_range (fun t : live g => projectiveRatio g t i)).toFinset,
      by simpa using projective_generates p g i⟩⟩
  exact ft

theorem select [CharZero k] (π : X ⟶ Spec (CommRingCat.of k)) [Smooth π]
    (D : X.Modules) (hD : fixedCanonical π D) (m n : ℕ) (_hm : 0 < m)
    (dimX : topologicalKrullDim X = n)
    (p : Y ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ projective I)
    [IsClosedImmersion (prod.lift p g)] (l : live g)
    (dimY : topologicalKrullDim Y = n) :
    letI := globalScalars π (linePower D m)
    letI := scalars π
    letI := scalars p
    ∀ (b : Module.Basis I k Γ(linePower D m,⊤)) (j : I), l.val = j →
    ∀ E : Y.functionField →ₐ[k] X.functionField,
      (∀ i, genericValue (linePower D m) (b i) =
        E (genericRatios g l i) • genericValue (linePower D m) (b j)) →
    ∃ (a : Fin n → I) (s : Fin (n+1) → Γ(linePower D m,⊤))
      (e : stalkSpace (linePower D m) (genericPoint X) ≃ₗ[X.functionField]
        PluriForm k X.functionField n m),
      s 0 = b j ∧ (∀ i : Fin n, s i.succ = b (a i)) ∧
      (∀ i : Fin n, e (genericValue (linePower D m) (s i.succ)) =
        E (genericRatios g l (a i)) • e (genericValue (linePower D m) (s 0))) ∧
      IndependentRatios k n m (fun i => e (genericValue (linePower D m) (s i))) := by
  classical
  letI := globalScalars π (linePower D m)
  letI := scalars π
  letI := scalars p
  intro b j hj E pull
  subst j
  letI : LocallyOfFiniteType p := image_ft p g
  have hd := function_field_dimension p
  rw [align p] at hd
  obtain ⟨r,hr,ht⟩ := hd
  have er : r = n := by exact_mod_cast hr.symm.trans dimY
  subst r
  let u := (Fintype.equivFin I).symm
  have hg := projective_field_generated p g u l
  have hrange : (Set.range fun i => genericRatios g l (u i)) = Set.range (genericRatios g l) := by
    ext x
    exact ⟨fun ⟨i,h⟩ => ⟨u i,h⟩,fun ⟨i,h⟩ => ⟨u.symm i,by simpa using h⟩⟩
  rw [align p, hrange] at hg
  obtain ⟨_,a,ha⟩ := independent_ratios_2832 (genericRatios g l) 1 one_ne_zero E n
    (by simpa only [div_one] using hg) ht
  have ai : AlgebraicIndependent k (fun i => E (genericRatios g l (a i))) := by
    simpa only [map_one, div_one] using ha
  -- Transport all the dependent module instances with the algebra structure.
  let comparison (alg : Algebra k X.functionField) : Prop :=
    letI := alg
    ∃ e : stalkSpace (linePower D m) (genericPoint X) ≃ₗ[X.functionField]
        PluriForm k X.functionField n m,
      ∀ t : Γ(linePower D m,⊤), t ≠ 0 → e (genericValue (linePower D m) t) ≠ 0
  have original : comparison (baseField π) :=
    GeoFiber2832.compare_fixed π D hD n m dimX
  have cmp : comparison (scalars π) := (congrArg comparison (align π)).mp original
  dsimp only [comparison] at cmp
  obtain ⟨e,he⟩ := cmp
  let s : Fin (n+1) → Γ(linePower D m,⊤) := Fin.cons (b l.val) (fun i => b (a i))
  have hs (i : Fin n) : s i.succ = b (a i) := by simp [s]
  have h0 : s 0 = b l.val := by simp [s]
  have formula (i : Fin n) : e (genericValue (linePower D m) (s i.succ)) =
      E (genericRatios g l (a i)) • e (genericValue (linePower D m) (s 0)) := by
    rw [hs, h0, pull (a i), map_smul]
  refine ⟨a,s,e,h0,hs,formula,?_,fun i => E (genericRatios g l (a i)),ai,formula⟩
  exact he _ (by rw [h0]; exact b.ne_zero _)

end
end Q473.CondSelect2832
