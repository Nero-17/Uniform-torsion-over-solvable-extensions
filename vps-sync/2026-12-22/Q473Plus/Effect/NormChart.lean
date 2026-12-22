import Mathlib
namespace Q473Plus.Effect.Payload
open MvPolynomial Matrix Module
variable {K L ι σ : Type} [Field K] [Field L] [Algebra K L] [Fintype ι] [DecidableEq ι]
    (b : Basis ι K L) (g : ι → MvPolynomial σ K)

noncomputable def normChart : MvPolynomial σ K :=
  (Matrix.of fun i j => ∑ k, g k * C (Algebra.leftMulMatrix b (b k) i j)).det

theorem normChart_eval (x : σ → K) :
    eval x (normChart b g) = Algebra.norm K (∑ i, eval x (g i) • b i) := by
  rw [normChart,RingHom.map_det,Algebra.norm_eq_matrix_det b]
  congr 1
  ext i j
  simp [Matrix.sum_apply,Matrix.smul_apply]

theorem normChart_ne (x : σ → K) :
    eval x (normChart b g) ≠ 0 ↔ ∃ i, eval x (g i) ≠ 0 := by
  rw [normChart_eval,Algebra.norm_ne_zero_iff_of_basis b]
  constructor
  · intro h
    by_contra! he
    exact h (by simp [he])
  · rintro ⟨i,hi⟩ hz
    exact hi (Fintype.linearIndependent_iff.mp b.linearIndependent _ hz i)

theorem normChart_homogeneous {d : ℕ} (hg : ∀ i, (g i).IsHomogeneous d) :
    (normChart b g).IsHomogeneous (Fintype.card ι * d) := by
  rw [normChart,Matrix.det_apply]
  apply IsHomogeneous.sum
  intro τ _
  have h := IsHomogeneous.prod Finset.univ
    (fun i => ∑ k, g k * C (Algebra.leftMulMatrix b (b k) (τ i) i))
    (fun _ => d) (fun i _ => IsHomogeneous.sum _ _ _ (fun k _ =>
      (hg k).mul (isHomogeneous_C σ _)))
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with e | e
  · simpa only [e,one_smul,Matrix.of_apply] using h
  · simpa [e] using h.neg

theorem normChart_open :
    {x : σ → K | eval x (normChart b g) ≠ 0} =
      ⋃ i, {x : σ → K | eval x (g i) ≠ 0} := by
  ext x
  simp only [Set.mem_ofPred_eq,Set.mem_iUnion,normChart_ne]

end Q473Plus.Effect.Payload
