import NumericOverlap
import NumericCross
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas MvPolynomial
variable {K R Ω I : Type} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  [CommRing R] [Algebra K R] [DecidableEq R] [Field Ω] [Algebra K Ω] {n : ℕ} [Fintype I]
  {machine : Nat.Partrec.Code} {solver : Input × ℤ →. Cut} (r : ChartReceipt K R machine solver)
  {T : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K))
  (g : T ⟶ projective I) [IsClosedImmersion (prod.lift t g)] (e : Fin n ≃ I)
  (u : Spec (CommRingCat.of R) ⟶ T) [IsOpenImmersion u]

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
theorem numericCrossGraph (base : u ≫ t = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (k i : live g) (hk : ⊤ ≤ u ⁻¹ᵁ projectiveOpen g k) (a : Fin n) (ha : e a = i.val)
    (row : Fin n → Formula K (Fin r.arity))
    (ok : ∀ b, chartExpression r.x (row b) = chartScalar u hk (allRatio g (e b) k)) :
    NumericGraph r t g e u Ω i (numericCross row a (List.finRange n)) := by
  letI := (baseRing t (projectiveOpen g i)).toAlgebra
  let av := projective_affine g t i
  have hb : av.fromSpec ≫ t =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(T,projectiveOpen g i))) := by
    have h := rechart_base av (RingEquiv.refl _) t (fun _ => rfl)
    change (Spec.map (𝟙 _) ≫ av.fromSpec) ≫ t = _ at h
    rw [Spec.map_id,Category.id_comp] at h
    exact h
  intro v w
  rw [numericCross_spec]
  have ev (b : Fin n) : chartExpression (fun j => v (r.x j)) (row b) =
      v (chartScalar u hk (allRatio g (e b) k)) := by rw [← expression_map,ok]
  simp only [List.mem_finRange,forall_const,ev,ha]
  constructor
  · intro cross
    have nz : v (chartScalar u hk (allRatio g i.val k)) ≠ 0 := by
      intro hz
      have h := cross (e.symm k.val)
      rw [e.apply_symm_apply,all_ratio_self,hz,zero_mul] at h
      simp [chartScalar] at h
    have mem : chartPoint u v (IsLocalRing.closedPoint Ω) ∈ av.fromSpec ''ᵁ ⊤ := by
      rw [Scheme.Hom.image_top_eq_opensRange,av.opensRange_fromSpec]
      exact numericOverlap g u v k i hk nz
    obtain ⟨w',hw⟩ := point_factor t av.fromSpec hb _ (point_base t u base v) mem
    have full : Algebra.adjoin K (Set.range fun j => allRatio g (e j) i) = ⊤ := by
      apply top_unique
      rw [← projective_generates t g i]
      apply Algebra.adjoin_mono
      rintro _ ⟨j,rfl⟩
      exact ⟨e.symm j.val,by simp only [e.apply_symm_apply]⟩
    have same : w.comp (aeval (fun j => allRatio g (e j) i)) =
        w'.comp (aeval (fun j => allRatio g (e j) i)) := by
      ext j
      simp only [AlgHom.comp_apply,aeval_X]
      exact mul_left_cancel₀ nz ((cross j).trans
        (numericCrossForward g u v k i hk av w' hw.symm (e j)).symm)
    have onto : Function.Surjective (aeval (R := K) (fun j => allRatio g (e j) i)) := by
      rw [← AlgHom.range_eq_top,← Algebra.adjoin_range_eq_range_aeval,full]
    have eq : w = w' := by
      apply AlgHom.ext
      intro b
      obtain ⟨p,rfl⟩ := onto b
      exact DFunLike.congr_fun same p
    rw [eq]
    exact hw.symm
  · intro eq j
    exact numericCrossForward g u v k i hk av w eq (e j)
end Q473Plus.Effect.Payload
