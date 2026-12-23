import s02_335_log_tail
import s02_335_closed
import s02_335_lattice_unit

namespace Q473.IntegralSeries335
open Matrix Filter

variable (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem factor (X Y : Matrix ι ι ℤ_[p]) (h : X = (p : ℤ_[p])^2 • Y) :
    ∃ u : (Matrix ι ι ℤ_[p])ˣ,
      HasSum (fun n : ℕ => ((-1 : ℚ_[p])^n / ((n+1 : ℕ) : ℚ_[p])) •
        (X.map (algebraMap ℤ_[p] ℚ_[p]))^(n+1))
        ((X * (u : Matrix ι ι ℤ_[p])).map (algebraMap ℤ_[p] ℚ_[p])) := by
  obtain ⟨a,T,hs,ha⟩ := Q473.LogTail335.tail p Y
  choose Z hZ using fun n => (ha n).2
  have hm : T ∈ Set.range (fun A : Matrix ι ι ℤ_[p] => (p : ℤ_[p]) • A) := by
    apply (Q473.CE74.padic_matrix_p_range_closed p ι).mem_of_tendsto hs
    apply Eventually.of_forall
    intro s
    refine ⟨∑ n ∈ s, Z n, ?_⟩
    change (p : ℤ_[p]) • (∑ n ∈ s, Z n) = ∑ n ∈ s, a n
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ => (hZ n).symm
  obtain ⟨W,hW⟩ := hm
  let E : Matrix ι ι ℤ_[p] ≃ₐ[ℤ_[p]] Module.End ℤ_[p] (ι → ℤ_[p]) :=
    Matrix.toLinAlgEquiv'
  have hu : IsUnit (1 + T) := by
    have hu' := (Q473Plus.Log335.lattice_unit p (ι → ℤ_[p]) (E W)).map E.symm
    simpa only [map_add, map_one, map_smul, AlgEquiv.symm_apply_apply, hW] using hu'
  obtain ⟨u,hu⟩ := hu
  refine ⟨u, ?_⟩
  let f := algebraMap ℤ_[p] ℚ_[p]
  let F : Matrix ι ι ℤ_[p] →+* Matrix ι ι ℚ_[p] := f.mapMatrix
  have hc : Continuous F := by
    apply continuous_matrix
    intro i j
    have cf : Continuous f := PadicInt.isOpenEmbedding_coe.continuous
    exact cf.comp
      ((continuous_id : Continuous (id : Matrix ι ι ℤ_[p] → _)).matrix_elem i j)
  have hx : F X = (p : ℚ_[p])^2 • Y.map f := by
    change X.map f = _
    rw [h, Matrix.map_smul' _ _ _ (map_mul _), map_pow, map_natCast]
  let b := fun n : ℕ => ((-1 : ℚ_[p])^n / ((n+1 : ℕ) : ℚ_[p])) • (F X)^(n+1)
  have hb : (fun n : ℕ => b (n+1)) = fun n => F X * F (a n) := by
    funext n
    have hn : F (a n) = ((-1 : ℚ_[p])^(n+1) / ((n+2 : ℕ) : ℚ_[p])) •
        (F X)^(n+1) := by
      rw [hx]
      exact (ha n).1
    dsimp only [b]
    rw [hn, mul_smul_comm, ← pow_succ']
  change HasSum b (F (X * (u : Matrix ι ι ℤ_[p])))
  apply (hasSum_nat_add_iff' 1).mp
  have h0 : b 0 = F X := by simp [b]
  rw [hb, hu, map_mul, map_add, map_one, mul_add, mul_one, Finset.sum_range_one,
    h0, add_sub_cancel_left]
  exact (hs.map F hc).mul_left (F X)

theorem integral_series_action {I : Type*} (x Y : I → Matrix ι ι ℤ_[p])
    (h : ∀ i, x i - 1 = (p : ℤ_[p])^2 • Y i) :
    ∃ (B : I → Matrix ι ι ℤ_[p]) (u : I → (Matrix ι ι ℤ_[p])ˣ),
      (∀ i, HasSum (fun n : ℕ => ((-1 : ℚ_[p])^n / ((n+1 : ℕ) : ℚ_[p])) •
        ((x i - 1).map (algebraMap ℤ_[p] ℚ_[p]))^(n+1))
        ((B i).map (algebraMap ℤ_[p] ℚ_[p]))) ∧
      (∀ i, B i = (x i - 1) * (u i : Matrix ι ι ℤ_[p])) ∧
      (⨆ i, LinearMap.range (Matrix.toLin' (x i - 1))) =
        ⨆ M : Submodule.span ℤ_[p] (Set.range B), LinearMap.range (Matrix.toLin' M.val) := by
  choose u hu using fun i => factor p (x i - 1) (Y i) (h i)
  let B := fun i => (x i - 1) * (u i : Matrix ι ι ℤ_[p])
  refine ⟨B,u,hu,fun _ => rfl,le_antisymm ?_ ?_⟩
  · refine iSup_le fun i => ?_
    let M : Submodule.span ℤ_[p] (Set.range B) :=
      ⟨B i, Submodule.subset_span (Set.mem_range_self i)⟩
    refine le_trans ?_ (le_iSup (fun A : Submodule.span ℤ_[p] (Set.range B) =>
      LinearMap.range (Matrix.toLin' A.val)) M)
    rintro _ ⟨v,rfl⟩
    refine ⟨(↑(u i)⁻¹ : Matrix ι ι ℤ_[p]) *ᵥ v, ?_⟩
    change ((x i - 1) * (u i : Matrix ι ι ℤ_[p])) *ᵥ
      ((↑(u i)⁻¹ : Matrix ι ι ℤ_[p]) *ᵥ v) = (x i - 1) *ᵥ v
    rw [mulVec_mulVec, mul_assoc, Units.mul_inv, mul_one]
  · let P := ⨆ i, LinearMap.range (Matrix.toLin' (x i - 1))
    refine iSup_le fun M => ?_
    rintro _ ⟨v,rfl⟩
    have act (A : Matrix ι ι ℤ_[p]) (hA : A ∈ Submodule.span ℤ_[p] (Set.range B)) :
        A *ᵥ v ∈ P := by
      induction hA using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ ih jh => rw [add_mulVec]; exact P.add_mem ih jh
      | smul z _ _ ih => rw [smul_mulVec]; exact P.smul_mem z ih
      | mem A hA =>
        obtain ⟨i,rfl⟩ := hA
        apply (show LinearMap.range (Matrix.toLin' (x i - 1)) ≤ P from
          le_iSup (fun j => LinearMap.range (Matrix.toLin' (x j - 1))) i)
        refine ⟨(u i : Matrix ι ι ℤ_[p]) *ᵥ v, ?_⟩
        rw [Matrix.toLin'_apply, mulVec_mulVec]
    exact act M.val M.property

end Q473.IntegralSeries335
