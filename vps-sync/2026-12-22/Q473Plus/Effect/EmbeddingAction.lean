import Q473Plus.Effect.GroundTableRegular
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge AlgebraicGeometry CornerTransport Matrix
set_option maxHeartbeats 1200000 in
theorem embedding_action {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (analytic : GeometricUniformisation) (ι : AlgebraicClosure K →+* ℂ) :
    ∃ (e : A.ComplexPoints ι ≃+ (Fin (2*A.dim) → Additive Circle))
      (ρ : ↥(geometricEndRing A) →+* Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℤ),
      (letI := A.analyticTopology ι; Continuous e ∧ Continuous e.symm) ∧
      Function.Injective ρ ∧ ∀ (f : ↥(geometricEndRing A)) (x : A.Points) a,
        e (A.toComplex ι (f.val x)) a = ∑ b, ρ f a b • e (A.toComplex ι x) b := by
  obtain ⟨P,hd⟩ := exists_geometric_pullback A
  obtain ⟨T⟩ := (analytic_from_geometric_uniformisation analytic).2 ι
  have ex : ∃ e : GroundComplexPoints ι P.variety ≃+ (Fin (2 * A.dim) → Additive Circle),
      letI := groundTopology ι P.variety
      Continuous e ∧ Continuous e.symm := by
    rw [← hd]
    exact ⟨T.torus P.variety, T.continuous P.variety⟩
  obtain ⟨t,ht,ht'⟩ := ex
  let := groundTopology ι P.variety
  let := A.analyticTopology ι
  obtain ⟨hf,hg⟩ := complexEval_continuous P ι
  let e := (complexEval P ι).symm.trans t
  have he : Continuous e := ht.comp hg
  have hinv : Continuous e.symm := hf.comp ht'
  have h (f : ↥(geometricEndRing A)) : ∃ M : Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℤ,
      ∀ x : A.Points, ∀ a, e (A.toComplex ι (f.val x)) a = ∑ b, M a b • e (A.toComplex ι x) b := by
    obtain ⟨F,hF⟩ := f.property
    let φ := e.toAddMonoidHom.comp ((F.complex ι).comp e.symm.toAddMonoidHom)
    obtain ⟨M,hm⟩ := continuous_torus_matrix circle_character φ (he.comp ((A.complex_continuous ι F).comp hinv))
    refine ⟨M,?_⟩
    intro x a
    have eq : φ (e (A.toComplex ι x)) = e (A.toComplex ι (f.val x)) := by
      change e (F.complex ι (e.symm (e (A.toComplex ι x)))) = _
      rw [e.symm_apply_apply,F.complex_toComplex,hF]
    exact (congrFun eq.symm a).trans (hm (e (A.toComplex ι x)) a)
  choose M hm using h
  have hzero : M 0 = 0 := by
    refine torus_matrix_unique (A := A) ι e 0 _ _ (hm 0) ?_
    intro x a
    change e (A.toComplex ι 0) a = _
    simp
  have hone : M 1 = 1 := by
    refine torus_matrix_unique (A := A) ι e 1 _ _ (hm 1) ?_
    intro x a
    change e (A.toComplex ι x) a = _
    simp [Matrix.one_apply, ite_smul]
  have hadd : ∀ f g, M (f + g) = M f + M g := by
    intro f g
    refine torus_matrix_unique (A := A) ι e (f + g) _ _ (hm _) ?_
    intro x a
    change e (A.toComplex ι (f.val x + g.val x)) a = _
    simp only [map_add, Pi.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    rw [hm f, hm g]
  have hmul : ∀ f g, M (f * g) = M f * M g := by
    intro f g
    refine torus_matrix_unique (A := A) ι e (f * g) _ _ (hm _) ?_
    intro x a
    change e (A.toComplex ι (f.val (g.val x))) a = _
    rw [hm f, integral_matrix_sum_mul]
    exact Finset.sum_congr rfl fun b _ => congrArg (fun z => M f a b • z) (hm g x b)
  have hi : Function.Injective M := by
    intro f g heq
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    apply A.toComplex_injective ι
    apply e.injective
    funext a
    exact (hm f x a).trans ((congrArg
      (fun N : Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℤ =>
        ∑ b, N a b • e (A.toComplex ι x) b) heq).trans (hm g x a).symm)
  let ρ : ↥(geometricEndRing A) →+* Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℤ :=
    { toFun := M
      map_one' := hone
      map_zero' := hzero
      map_add' := hadd
      map_mul' := hmul }
  exact ⟨e, ρ, ⟨he,hinv⟩, hi, hm⟩
end Q473Plus.Effect.RankTables
