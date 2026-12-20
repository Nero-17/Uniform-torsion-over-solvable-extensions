import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Q473Plus.Lie.Greenberg

theorem exists_fin_basis_rows {K M σ : Type} [Field K] [AddCommGroup M]
    [Module K M] [Finite σ] (v : σ → M)
    (hv : Submodule.span K (Set.range v) = ⊤) :
    ∃ n : ℕ, ∃ c : Fin n → σ, LinearIndependent K (v ∘ c) ∧
      Submodule.span K (Set.range (v ∘ c)) = ⊤ := by
  classical
  let _ := Module.Finite.span_of_finite K (Set.finite_range v)
  obtain ⟨f,hf,hs,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose c hc using hf
  have he : v ∘ c = f := funext hc
  refine ⟨_,c,?_⟩
  rw [he]
  exact ⟨hi,hs.trans hv⟩

theorem exists_nonsingular_columns
    {K σ ι : Type} [Field K] [Finite σ] [Fintype ι] [DecidableEq ι]
    (F : ι → σ → K) (hF : LinearIndependent K F) :
    ∃ c : ι → σ, (Matrix.of (fun i j => F i (c j))).det ≠ 0 := by
  classical
  let _ := Fintype.ofFinite σ
  let M : Matrix ι σ K := Matrix.of F
  have hrow : LinearIndependent K M.row := hF
  have hrank : Module.finrank K (Submodule.span K (Set.range M.col)) =
      Fintype.card ι :=
    (Matrix.rank_eq_finrank_span_cols M).symm.trans hrow.rank_matrix
  have hex := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.col)
  rw [hrank] at hex
  obtain ⟨f, hf, _, hlin⟩ := hex
  choose a ha using hf
  let e := Fintype.equivFin ι
  let c : ι → σ := fun j => a (e j)
  let N : Matrix ι ι K := Matrix.of (fun i j => F i (c j))
  have heq : N.col = f ∘ e := funext fun j => ha (e j)
  have hcol : LinearIndependent K N.col := by
    rw [heq]
    exact hlin.comp e e.injective
  have hunit : IsUnit N := Matrix.linearIndependent_col_iff_isUnit.mp hcol
  exact ⟨c, ((Matrix.isUnit_iff_isUnit_det N).mp hunit).ne_zero⟩

end Q473Plus.Lie.Greenberg

