import CommonRatio
import Q473Plus.Effect.GenericCancel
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
theorem ratio_of_negative_tuple {d : ℕ} (dimension : topologicalKrullDim X = d) (hd : 0 < d) :
    letI := baseField π
    let A := fun k => imageRing π (U k)
    let h := fun k => pivots g (idx k)
    ∀ (H : Fin l → X.functionField × (∀ k, A k))
      (_hm : ∀ q, H q ∈ tupleSpace A h t (1,0))
      (_he : ∀ q, (H q).1 = (pivots g (liveEnum q) : X.functionField)⁻¹)
      (e : ℕ), 0 < e → ∀ s ∈ tupleSpace A h t (-1,e), s ≠ 0 → ratioDimension π D = d := by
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
  obtain ⟨den,hden⟩ := regular_glue π D U f hp t normalized cover e
    (s.1 * (H q₀).1) can
  have den_ne : genericValue (linePower D e) den ≠ 0 := by
    change (linePower D e).presheaf.germ ⊤ (genericPoint X) trivial den ≠ 0
    rw [hden i]
    exact smul_ne_zero (mul_ne_zero hu (pow_ne_zero _ (t i).ne_zero))
      (frame_germ_ne _ _ _ _)
  obtain ⟨m,hm'⟩ := Nat.exists_eq_succ_of_ne_zero hepos.ne'
  refine ratio_of_coordinates π D (m := m) tr _ hz ?_
  intro q
  rw [← Nat.succ_eq_add_one,← hm']
  obtain ⟨num,hnum⟩ := regular_glue π D U f hp t normalized cover e
    (s.1 * (H q₀).1 * ((H (p q)).1 / (H q₀).1)) (fun k => forms k q)
  refine ⟨den,den_ne,num,?_⟩
  rw [hnum i,hden i,smul_smul]
  congr 1
  ring
#print axioms ratio_of_negative_tuple
end
end Q473Plus.Effect.Payload
