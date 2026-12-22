import Q473Plus.Effect.ChartTuple
import Q473Plus.Effect.ProjectiveImage
import Q473Plus.Effect.ImageFraction
import Q473Plus.Effect.ExtractRatios
import Q473Plus.Effect.SchemeCitations
import Q473Plus.Effect.CodedProjectiveCertificates
import Q473Plus.Effect.TableFractionScan
import Q473Plus.Effect.RankMatches
import Q473Plus.Effect.TableChartOnto
namespace Q473Plus.Effect
open scoped Pointwise
theorem section_power_inputs {K S J I Q : Type} [Field K] [Field S] [Algebra K S]
    (A : J → Subalgebra K S) (h t : J → Sˣ) {e : ℕ}
    (H : I → S × (∀ j, A j)) (hh : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (s : S × (∀ j, A j)) (hs : s ∈ tupleSpace A h t (-1,e)) (nz : s ≠ 0)
    (i : I) (hi : (H i).1 ≠ 0) (p : Q → I) :
    s.1 * (H i).1 ≠ 0 ∧
    (∀ k, s.1 * (H i).1 * (t k : S)^e ∈ A k) ∧
    (∀ k q, s.1 * (H i).1 * ((H (p q)).1 / (H i).1) * (t k : S)^e ∈ A k) := by
  have sn : s.1 ≠ 0 := fun z => nz (tuple_injective A h t _ hs (Submodule.zero_mem _) z)
  have reg (j : I) (k : J) : s.1 * (H j).1 * (t k : S)^e ∈ A k := by
    have mem : s * H j ∈ tupleSpace A h t (0,e) := by
      simpa [Prod.mk_add_mk] using tuple_mul A h t _ _ (Submodule.mul_mem_mul hs (hh j))
    have g : (s * H j).1 ∈ chartSpace A h t (0,e) := by
      rw [← tuple_generic]
      exact ⟨_,mem,rfl⟩
    simpa [chartFactor] using g k
  refine ⟨mul_ne_zero sn hi,reg i,?_⟩
  intro k q
  rw [mul_assoc s.1, mul_div_cancel₀ _ hi]
  exact reg (p q) k
end Q473Plus.Effect
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {I L T : Type} [Fintype I] [Field L] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)] {l d : ℕ}
theorem projective_ratio_independent (e : Fin l ≃ live g)
    (H : Fin l → X.functionField × T)
    (he : ∀ q, (H q).1 = (pivots g (e q) : X.functionField)⁻¹)
    (hd : letI := baseField π
          Algebra.trdeg L X.functionField = d) :
    letI := baseField π
    ∀ q₀ : Fin l, ∃ u : Fin d → Fin l,
      AlgebraicIndependent L (fun j => (H (u j)).1 / (H q₀).1) := by
  let := baseField π
  intro q₀
  let : Nonempty (projectiveOpen g (e q₀)) := (e q₀).property
  let B := imageRing π (projectiveOpen g (e q₀))
  let s := Set.range fun q => (H q).1 / (H q₀).1
  have sub : B ≤ Algebra.adjoin L s := by
    unfold B
    rw [projective_image π g (e q₀)]
    apply Algebra.adjoin_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨e.symm j, by simp only [he, e.apply_symm_apply, inv_div_inv]⟩
  have : IsFractionRing B X.functionField :=
    image_fraction π _ (projective_affine g π (e q₀))
  have gen : IntermediateField.adjoin L s = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨⟨u,v⟩,eq⟩ := IsLocalization.surj (nonZeroDivisors B) y
    have nz : (v.val : X.functionField) ≠ 0 :=
      fun bad => (mem_nonZeroDivisors_iff_ne_zero.mp v.property) (Subtype.ext bad)
    exact IntermediateField.mem_adjoin_iff_div.mpr
      ⟨u,sub u.property,v.val,sub v.val.property,(eq_div_iff nz).mpr eq⟩
  have alg : Algebra.IsAlgebraic (IntermediateField.adjoin L s) X.functionField := by
    rw [gen]
    infer_instance
  obtain ⟨z,hz,mem⟩ := extract_ratios s hd alg
  unfold s Set.range at mem
  simp only [Set.mem_ofPred_eq] at mem
  choose u hu using mem
  refine ⟨u, ?_⟩
  rw [show (fun j => (H (u j)).1 / (H q₀).1) = z from funext hu]
  exact hz.1
end Q473Plus.Effect.Payload
namespace Q473Plus.Effect.Payload
open Filter CategoryTheory AlgebraicGeometry CategoryTheory.Limits
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {L J I : Type} [Field L] [Fintype I]
  (π : X ⟶ Spec (CommRingCat.of L)) [IsProper π] (U : J → X.Opens) [∀ j, Nonempty (U j)]
  (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
  (idx : J → live g) (t : J → X.functionFieldˣ) (i : J) {l : ℕ}
  (liveEnum : Fin l ≃ live g) (D : X.Modules)
  (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
  (refs : SchemeCitations) (cover : iSup U = ⊤) (hp : ∀ i, genericPoint X ∈ U i)
  (norm : ∀ i k, chartFactor (fun j => pivots g (idx j)) t (0,1) i • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      chartFactor (fun j => pivots g (idx j)) t (0,1) k • D.presheaf.germ _ _ (hp k)
        (frameOfIso D (U k) (f k)))
include i refs cover norm in
set_option maxHeartbeats 2200000 in
theorem big_of_negative_tuple {d : ℕ} (dimension : topologicalKrullDim X = d) (hd : 0 < d) :
    letI := baseField π
    let A := fun k => imageRing π (U k)
    let h := fun k => pivots g (idx k)
    ∀ (H : Fin l → X.functionField × (∀ k, A k))
      (_hm : ∀ q, H q ∈ tupleSpace A h t (1,0))
      (_he : ∀ q, (H q).1 = (pivots g (liveEnum q) : X.functionField)⁻¹)
      (e : ℕ), 0 < e → ∀ s ∈ tupleSpace A h t (-1,e), s ≠ 0 → bigLine π D := by
  letI := baseField π
  intro A h H hm he e hepos s hs hn
  let q₀ := liveEnum.symm (idx i)
  have hq : (H q₀).1 ≠ 0 := by rw [he]; exact inv_ne_zero (pivots g _).ne_zero
  have normalized : ∀ j k, (t j : X.functionField) • D.presheaf.germ _ _ (hp j)
        (frameOfIso D (U j) (f j)) =
      (t k : X.functionField) • D.presheaf.germ _ _ (hp k) (frameOfIso D (U k) (f k)) := by
    simpa [chartFactor] using norm
  have tr := (scheme_references refs).dimension π d dimension
  obtain ⟨p,hz⟩ := projective_ratio_independent π g liveEnum H he tr q₀
  obtain ⟨hu,can,forms⟩ := section_power_inputs A h t H hm s hs hn q₀ hq p
  refine ⟨d,dimension,(e*d)^d,frequently_atTop.mpr ?_⟩
  intro r
  refine ⟨e*(d*r),le_trans (Nat.le_mul_of_pos_left r hd)
    (Nat.le_mul_of_pos_left _ hepos),?_⟩
  rw [← power_eq]
  conv_lhs => rw [← mul_assoc,mul_pow]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ r) d).trans
    (power_growth π D U f hp t normalized cover i _ _ hu can forms r hz
      (refs.sections π _ (power_line D U cover _ f))))
end
end Q473Plus.Effect.Payload
