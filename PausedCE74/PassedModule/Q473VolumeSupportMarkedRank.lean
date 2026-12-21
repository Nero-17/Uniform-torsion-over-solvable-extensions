import Q473VolumeSupportLayerError
open Module
namespace Q473Plus.Cad

theorem volumeSupportBranchRank (e d m n : ℕ) (q : ℝ)
    (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (C D : ℕ → ℝ) (empty : finrank ℂ (V 0) = 0)
    (layer : ∀ j < e, (finrank ℂ (V (j+1)) : ℝ) - finrank ℂ (V j) ≤
      (d : ℝ) * q + ((d : ℝ) * C j + D j) * (m : ℝ) ^ n) :
    (finrank ℂ (V e) : ℝ) ≤ (e : ℝ) * (d * q) +
      (∑ j ∈ Finset.range e, ((d : ℝ) * C j + D j)) * (m : ℝ) ^ n := by
  let dim : ℕ → ℝ := fun j => (finrank ℂ (V j) : ℝ)
  have hz : dim 0 = 0 := by simp only [dim, empty, Nat.cast_zero]
  have h := volumeSupportLayerErrorSum e e d m n q dim C D
    (fun j hj => layer j (lt_of_lt_of_le hj (min_le_left _ _)))
  rw [min_self, hz, sub_zero] at h
  exact h

theorem volumeSupportMarkedRank {I A : Type} (marked : Finset I)
    [AddCommGroup A] [Module ℂ A] (e d : I → ℕ) (m n : ℕ) (q : ℝ)
    (V : ↥marked → ℕ → Type)
    [∀ i j, AddCommGroup (V i j)] [∀ i j, Module ℂ (V i j)]
    [∀ i j, FiniteDimensional ℂ (V i j)]
    (res : ∀ i : ↥marked, A →ₗ[ℂ] V i (e i.val))
    (C D : ↥marked → ℕ → ℝ) (empty : ∀ i, finrank ℂ (V i 0) = 0)
    (layer : ∀ i : ↥marked, ∀ j < e i.val,
      (finrank ℂ (V i (j+1)) : ℝ) - finrank ℂ (V i j) ≤
      (d i.val : ℝ) * q + ((d i.val : ℝ) * C i j + D i j) * (m : ℝ) ^ n) :
    (finrank ℂ (LinearMap.range (LinearMap.pi res)) : ℝ) ≤
      ((∑ i ∈ marked, e i * d i : ℕ) : ℝ) * q +
      (∑ i : ↥marked, ∑ j ∈ Finset.range (e i.val),
        ((d i.val : ℝ) * C i j + D i j)) * (m : ℝ) ^ n := by
  classical
  have mass : (∑ i : ↥marked, e i.val * d i.val) = ∑ i ∈ marked, e i * d i :=
    Finset.sum_attach marked (fun i => e i * d i)
  have h := (LinearMap.range (LinearMap.pi res)).finrank_le
  rw [Module.finrank_pi_fintype] at h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun (i : ↥marked) _ =>
    volumeSupportBranchRank (e i.val) (d i.val) m n q (V i) (C i) (D i)
      (empty i) (layer i))
  rw [← mass, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_add_distrib] at hs
  simp only [Nat.cast_mul, mul_assoc]
  refine le_trans ?_ hs
  exact_mod_cast h

end Q473Plus.Cad

