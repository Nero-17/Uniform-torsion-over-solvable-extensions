import s09_2276_block_coords
import s09_2276_0_conditional

namespace Q473.BlockLift2276
open scoped TensorProduct
open Matrix
noncomputable section

variable {n : ℕ} {d : Fin n → ℕ} {V : Type} [CommRing V]

def weightedTrace (d : Fin n → ℕ) (V : Type) [CommRing V] (m : Fin n → ℕ) :
    Blocks d V →ₗ[V] Blocks d V →ₗ[V] V :=
  LinearMap.mk₂ V
    (fun X Y : Blocks d V => ∑ i, m i • Matrix.trace (X i * Y i))
    (by
      intros
      simp only [Pi.add_apply, add_mul, Matrix.trace_add, smul_add, Finset.sum_add_distrib])
    (by
      intros
      simp only [Pi.smul_apply, Matrix.smul_mul, Matrix.trace_smul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact smul_comm _ _ _)
    (by
      intros
      simp only [Pi.add_apply, mul_add, Matrix.trace_add, smul_add, Finset.sum_add_distrib])
    (by
      intros
      simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact smul_comm _ _ _)

theorem weightedTrace_apply (m : Fin n → ℕ) (X Y : Blocks d V) :
    weightedTrace d V m X Y = ∑ i, m i • Matrix.trace (X i * Y i) := rfl

variable {J O R : Type} [Fintype J] [DecidableEq J]
  [CommRing O] [Algebra O V] [Ring R] [Algebra O R]

theorem block_gram (F : (V ⊗[O] R) →ₐ[V] Blocks d V)
    (e : J ≃ Entry d) (b : Module.Basis J O R) (m : Fin n → ℕ) :
    let C := entryBasis V e
    let P := LinearMap.toMatrix (b.baseChange V) C F.toLinearMap
    let X := fun k => F ((b.baseChange V) k)
    let D := weightedTrace d V m
    let G := Matrix.of fun i j => D (C i) (C j)
    let H := Matrix.of fun i j => D (X i) (X j)
    H = Pᵀ * G * P ∧ H.det = P.det ^ 2 * G.det ∧ P.det ^ 2 ∣ H.det := by
  intro C P X D G H
  have coords (k : J) : X k = ∑ i, P i k • C i := by
    simp only [P, LinearMap.toMatrix_apply]
    exact (C.sum_repr (X k)).symm
  have hg : H = Pᵀ * G * P :=
    Q473.CE74.Gram2276.gram_expansion D C X P coords
  have hd : H.det = P.det ^ 2 * G.det := by
    rw [hg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  exact ⟨hg, hd, G.det, hd⟩

end
end Q473.BlockLift2276

#print axioms Q473.BlockLift2276.block_gram
