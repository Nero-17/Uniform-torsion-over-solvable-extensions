import ExactJoinLie19Basis
import ExactJoinLie19Rows

namespace Q473Plus.Lie.Grid
open Greenberg MvPolynomial

theorem choose_minor {K M σ ι : Type} [Field K] [AddCommGroup M] [Module K M]
    [Fintype σ] [DecidableEq σ] [Finite ι]
    (φ : MvPolynomial σ ℤ →+* K) (a : ι → MvPolynomial σ ℤ)
    (w : σ → M) (v : ι → M)
    (hv : Submodule.span K (Set.range v) = ⊤)
    (e : ∀ i, v i = ∑ j, φ (pderiv j (a i)) • w j) :
    ∃ (n : ℕ) (c : Fin n → ι) (b : Fin n → σ),
      φ (minorValue (List.ofFn (a ∘ c)) (List.ofFn b)) ≠ 0 ∧
      Submodule.span K (Set.range (v ∘ c)) = ⊤ := by
  obtain ⟨n,c,hi,hs⟩ := exists_fin_basis_rows v hv
  let rows := fun i : Fin n => fun j : σ => φ (pderiv j (a (c i)))
  let L : (σ → K) →ₗ[K] M :=
    { toFun := fun x => ∑ j, x j • w j
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro r x; simp [Finset.smul_sum, mul_smul] }
  have hh : v ∘ c = L ∘ rows := funext fun i => e (c i)
  rw [hh] at hi
  have hr : LinearIndependent K rows := LinearIndependent.of_comp L hi
  obtain ⟨b,hb⟩ := exists_nonsingular_columns rows hr
  exact ⟨n,c,b,minor_outside_of_det φ (a ∘ c) b hb,hs⟩

end Q473Plus.Lie.Grid
