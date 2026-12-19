import Q473.PolarBridge.PolarizedSources

/-! Finiteness of polarized automorphisms from the integral Betti action.
The trace of the polarization on a difference of two isometries is at
most four times its trace on the identity. Reduction modulo a larger
integer separates the isometries in the geometric endomorphism order. -/

noncomputable section
namespace Q473.PolarBridge

open Q473.Polar Q473.Variety Q473.ModelBridge Matrix

namespace BettiComparison

variable {R ι : Type} [Ring R] [Fintype ι] [DecidableEq ι]

private theorem block_faithful (ρ : R →+* Matrix ι ι ℝ)
    (hρ : Function.Injective ρ) : Function.Injective (blockRealization ρ) := by
  intro A B h
  apply Matrix.ext
  intro i j
  apply hρ
  apply Matrix.ext
  intro a b
  fin_cases i <;> fin_cases j
  · exact congrArg (fun M => M (Sum.inl a) (Sum.inl b)) h
  · exact congrArg (fun M => M (Sum.inl a) (Sum.inr b)) h
  · exact congrArg (fun M => M (Sum.inr a) (Sum.inl b)) h
  · exact congrArg (fun M => M (Sum.inr a) (Sum.inr b)) h

private theorem block_integral (ρ : R →+* Matrix ι ι ℝ)
    (hint : ∀ x, ∃ z : ℤ, trace (ρ x) = (z : ℝ))
    (M : Matrix (Fin 2) (Fin 2) R) :
    ∃ z : ℤ, trace (blockRealization ρ M) = (z : ℝ) := by
  obtain ⟨a, ha⟩ := hint (M 0 0)
  obtain ⟨b, hb⟩ := hint (M 1 1)
  refine ⟨a + b, ?_⟩
  rw [Int.cast_add, ← ha, ← hb]
  unfold Matrix.trace
  rw [Fintype.sum_sum_type]
  rfl

omit [DecidableEq ι] in
private theorem trace_gram_pos {H M : Matrix ι ι ℝ} (hH : H.PosDef)
    (hM : M ≠ 0) : 0 < trace (Mᵀ * H * M) := by
  have col_ne : ∃ j, (fun i => M i j) ≠ 0 := by
    by_contra! h
    exact hM (Matrix.ext fun i j => congrFun (h j) i)
  obtain ⟨j, hj⟩ := col_ne
  rw [Matrix.mul_assoc, Matrix.trace]
  apply Finset.sum_pos'
  · intro k _
    have h := hH.posSemidef.dotProduct_mulVec_nonneg (fun i => M i k)
    rw [star_trivial] at h
    exact h
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    have h := hH.dotProduct_mulVec_pos hj
    rw [star_trivial] at h
    exact h

variable [StarRing R]

private theorem finite_isometries [AddGroup.FG R] (ρ : R →+* Matrix ι ι ℝ)
    (hρ : Function.Injective ρ) (hstar : ∀ x, ρ (star x) = (ρ x)ᵀ)
    (hint : ∀ x, ∃ z : ℤ, trace (ρ x) = (z : ℝ))
    (H : R) (hH : (ρ H).PosDef) :
    Finite {f : Rˣ // star f.val * H * f.val = H} := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (4 * trace (ρ H)) 0)
  have hnpos := (le_max_right _ _).trans_lt hn
  have hnzero : n ≠ 0 := by exact_mod_cast hnpos.ne'
  let multiples := (nsmulAddMonoidHom (α := R) n).range
  have : Finite (R ⧸ multiples) :=
    AddSubgroup.finiteIndex_iff_finite_quotient.mp
      (AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg R hnzero)
  let q (x : R) := trace (ρ (star x * H * x))
  have qpos (x : R) (hx : x ≠ 0) : 0 < q x := by
    unfold q
    rw [map_mul, map_mul, hstar]
    exact trace_gram_pos hH (fun e => hx (hρ (e.trans (map_zero ρ).symm)))
  have qnonneg (x : R) : 0 ≤ q x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [q]
    · exact (qpos x hx).le
  have parallelogram (x y : R) : q (x + y) + q (x - y) = 2 * q x + 2 * q y := by
    simp only [q, star_add, star_sub, add_mul, sub_mul, mul_add, mul_sub, map_add,
      map_sub, trace_add, trace_sub]
    ring
  refine Finite.of_injective (fun f : {f : Rˣ // star f.val * H * f.val = H} =>
    (f.val.val : R ⧸ multiples)) ?_
  intro f g he
  apply Subtype.ext
  apply Units.ext
  apply sub_eq_zero.mp
  by_contra hne
  have hmem : f.val.val - g.val.val ∈ multiples := QuotientAddGroup.eq_iff_sub_mem.mp he
  obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.mp hmem
  change n • y = f.val.val - g.val.val at hy
  obtain ⟨z, hz⟩ := hint (star (f.val.val - g.val.val) * H * y)
  have hd : q (f.val.val - g.val.val) = (n : ℝ) * (z : ℝ) := by
    calc
      _ = trace (ρ (star (f.val.val - g.val.val) * H * (n • y))) := by rw [hy]
      _ = _ := by rw [mul_smul_comm, map_nsmul, trace_smul, hz, nsmul_eq_mul]
  have hpos := qpos _ hne
  rw [hd] at hpos
  have hzpos : 0 < z := by exact_mod_cast pos_of_mul_pos_right hpos hnpos.le
  have hone : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hf : q f.val.val = trace (ρ H) := by unfold q; rw [f.property]
  have hg : q g.val.val = trace (ρ H) := by unfold q; rw [g.property]
  have hsum := parallelogram f.val.val g.val.val
  rw [hf, hg, hd] at hsum
  linarith only [hsum, qnonneg (f.val.val + g.val.val),
    (le_max_left _ _).trans_lt hn, mul_le_mul_of_nonneg_left hone hnpos.le]

variable {N : ℕ} (D : BettiComparison R N)

private theorem real_trace_integral (x : R) : ∃ z : ℤ, trace (D.realAction x) = (z : ℝ) := by
  let _ := D.ring
  choose z hz using fun i => D.lattice x i i
  refine ⟨∑ i, z i, ?_⟩
  change trace (D.ρ (D.f x)) = _
  rw [D.conjugate, trace_mul_cycle, D.inverse, Matrix.one_mul, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (D.rat (D.f x) i i : ℝ) = _
  rw [hz, Rat.cast_intCast]

theorem finite_four_isometries (H : FourMatrix R) (hH : Valid D.realAction H) :
    Finite {f : (FourMatrix R)ˣ // star f.val * H * f.val = H} := by
  let _ := D.ring
  let _ := D.starA
  let _ := D.alg
  have : Module.Finite ℤ R := bettiOrder_finite D.f D.rat D.hinj D.faithful D.lattice
  let entries : FourMatrix R →+ (Fin 2 → Fin 2 → Fin 2 → Fin 2 → R) :=
    { toFun := fun M i j a b => M i j a b
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have : AddGroup.FG (FourMatrix R) := Module.Finite.iff_addGroup_fg.mp
    (Module.Finite.of_injective entries.toIntLinearMap (fun _ _ h => h))
  have real_inj : Function.Injective D.realAction :=
    (bettiReal_injective D.rat D.ρ D.B D.C D.inverse D.conjugate D.faithful).comp D.hinj
  have real_star (x : R) : D.realAction (star x) = (D.realAction x)ᵀ :=
    (congrArg D.ρ (D.hstar x)).trans (D.hρ (D.f x))
  exact finite_isometries (blockRealization (blockRealization D.realAction))
    (block_faithful _ (block_faithful _ real_inj))
    (blockRealization_star _ (blockRealization_star _ real_star))
    (block_integral _ (block_integral _ D.real_trace_integral)) H hH.1

end BettiComparison

theorem PolarizedSources.finite_polarIso {K : Type} [Field K] [NumberField K]
    {B : AbelianVariety K} (Z : PolarizedSources B)
    (F : IntermediateField K (AlgebraicClosure K)) :
    letI := Z.rosati
    letI := Z.starF F
    ∀ H, Valid (Z.bettiF F).realAction H → Finite (PolarIso H H) := by
  let _ := Z.rosati
  let _ := Z.starF F
  intro H hH
  exact Z.betti.finite_four_isometries (fieldMatrixMap Z.X F H) hH

end Q473.PolarBridge
end
