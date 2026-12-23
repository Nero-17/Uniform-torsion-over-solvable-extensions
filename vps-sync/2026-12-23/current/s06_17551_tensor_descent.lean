import s06_17551_split_tensor_eval
import s06_17671_swap_basechange

namespace Q473.TensorDescent17551
open Polynomial MultTrace1755 CE74.Swap17671 BlockEval17551
open scoped TensorProduct Kronecker Matrix
noncomputable section
set_option maxHeartbeats 2000000

variable {L B W : Type*} [Field L] [AddCommGroup W] [Module L W]
  [Fintype B] [DecidableEq B] (I M : B → Type*)
  [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]
  [∀ b, Fintype (M b)] [∀ b, DecidableEq (M b)]
  (u : W ≃ₗ[L] ∀ b, (I b × M b) → L)

abbrev J := Σ b, I b × M b
#print axioms J

def flatten : W ≃ₗ[L] J I M → L where
  toFun w i := u w i.1 i.2
  invFun f := u.symm (fun b i => f ⟨b,i⟩)
  left_inv w := u.symm_apply_apply w
  right_inv f := by
    funext i
    change u (u.symm (fun b j => f ⟨b,j⟩)) i.1 i.2 = f i
    rw [u.apply_symm_apply]
  map_add' x y := by funext i; simp
  map_smul' a x := by funext i; simp
#print axioms flatten

def basis : Module.Basis (J I M) L W := Module.Basis.ofEquivFun (flatten I M u)
#print axioms basis

def square : W ⊗[L] W ≃ₗ[L] (J I M × J I M) → L :=
  ((basis I M u).tensorProduct (basis I M u)).equivFun
#print axioms square

def coords (b c : B) : W ⊗[L] W →ₗ[L] Idx I M b c → L where
  toFun z i := square I M u z (⟨b,i.1⟩,⟨c,i.2⟩)
  map_add' z w := by funext i; simp
  map_smul' a z := by funext i; simp
#print axioms coords

theorem coords_tmul (b c : B) (v w : W) (i : Idx I M b c) :
    coords I M u b c (v ⊗ₜ[L] w) i = u v b i.1 * u w c i.2 := by
  change square I M u (v ⊗ₜ[L] w) (⟨b,i.1⟩,⟨c,i.2⟩) = _
  rw [square, Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply]
  simp only [basis, Module.Basis.ofEquivFun_repr_apply, smul_eq_mul]
  exact mul_comm _ _
#print axioms coords_tmul

theorem joint (z w : W ⊗[L] W)
    (h : ∀ b c, coords I M u b c z = coords I M u b c w) : z = w := by
  apply (square I M u).injective
  funext p
  rcases p with ⟨⟨b,i⟩,⟨c,j⟩⟩
  exact congrFun (h b c) (i,j)
#print axioms joint

theorem kron_vec {P Q : Type*} [Fintype P] [Fintype Q]
    (A : Matrix P P L) (D : Matrix Q Q L) (v : P → L) (w : Q → L)
    (i : P × Q) :
    (A *ᵥ v) i.1 * (D *ᵥ w) i.2 =
      ((A ⊗ₖ D) *ᵥ (fun j : P × Q => v j.1 * w j.2)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  change A i.1 a * v a * (D i.2 d * w d) =
    A i.1 a * D i.2 d * (v a * w d)
  ring
#print axioms kron_vec

theorem coord_map (f h : Module.End L W) (A D : SplitDual17550.Block I L)
    (hf : ∀ v b, u (f v) b = repeatAction (M b) (A b) *ᵥ u v b)
    (hh : ∀ v b, u (h v) b = repeatAction (M b) (D b) *ᵥ u v b)
    (b c : B) (z : W ⊗[L] W) :
    coords I M u b c (TensorProduct.map f h z) =
      (repeatAction (M b) (A b) ⊗ₖ repeatAction (M c) (D c)) *ᵥ coords I M u b c z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.mulVec_add]
  | tmul v w =>
    rw [TensorProduct.map_tmul]
    funext i
    rw [coords_tmul, hf, hh]
    have hcoord : coords I M u b c (v ⊗ₜ[L] w) =
        fun j => u v b j.1 * u w c j.2 :=
      funext (coords_tmul I M u b c v w)
    rw [hcoord]
    exact kron_vec _ _ _ _ i
#print axioms coord_map

theorem eval_coords (T : Module.End L W) (H : ∀ b c, Block I M L b c)
    (b c : B) (q : W →ₗ[L] Idx I M b c → L)
    (h : ∀ w, q (T w) = H b c *ᵥ q w) (P : L[X]) (w : W) :
    q (aeval T P w) = (aeval H P b c) *ᵥ q w := by
  induction P using Polynomial.induction_on generalizing w with
  | C a =>
    rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    change q (a • w) = (a • (1 : Block I M L b c)) *ᵥ q w
    rw [map_smul, Matrix.smul_mulVec, Matrix.one_mulVec]
  | add p r hp hr =>
    rw [map_add, map_add]
    change q (aeval T p w + aeval T r w) =
      (aeval H p b c + aeval H r b c) *ᵥ q w
    rw [map_add, hp, hr, Matrix.add_mulVec]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc,
      map_mul (aeval T) (C a * X ^ n) X,
      map_mul (aeval H) (C a * X ^ n) X, aeval_X, aeval_X]
    change q (aeval T (C a * X ^ n) (T w)) =
      (aeval H (C a * X ^ n) b c * H b c) *ᵥ q w
    rw [ih, h, Matrix.mulVec_mulVec]
#print axioms eval_coords

variable {K V ι : Type*} [Field K] [Algebra K L] [AddCommGroup V] [Module K V]
    [Fintype ι] (e d : ι → Module.End K V)
    (v : (L ⊗[K] V) ≃ₗ[L] ∀ b, (I b × M b) → L)
    (E D : ι → SplitDual17550.Block I L)
    (he : ∀ t z b, v ((e t).baseChange L z) b = repeatAction (M b) (E t b) *ᵥ v z b)
    (hd : ∀ t z b, v ((d t).baseChange L z) b = repeatAction (M b) (D t b) *ᵥ v z b)

include he hd in
theorem split_action (b c : B) (z : (L ⊗[K] V) ⊗[L] (L ⊗[K] V)) :
    coords I M v b c (SL L e d z) =
      SplitTensorEval17551.S I M E D b c *ᵥ coords I M v b c z := by
  simp only [SL, LinearMap.sum_apply, map_sum, SplitTensorEval17551.S, Matrix.sum_mulVec]
  apply Finset.sum_congr rfl
  intro t _
  exact coord_map I M v _ _ (E t) (D t) (he t) (hd t) b c z
#print axioms split_action

theorem faithful (L : Type*) [Field L] [Algebra K L] (f : Module.End K V)
    (hf : Module.End.baseChangeHom K L V f = 0) : f = 0 := by
  apply LinearMap.ext
  intro w
  have hz := LinearMap.congr_fun hf ((1 : L) ⊗ₜ[K] w)
  change f.baseChange L ((1 : L) ⊗ₜ[K] w) = 0 at hz
  rw [LinearMap.baseChange_tmul, Module.FaithfullyFlat.one_tmul_eq_zero_iff] at hz
  exact hz
#print axioms faithful

theorem descend (L : Type*) [Field L] [Algebra K L] (g : ℕ)
    (h : aeval (SL L e d) (F L g) = 0) : aeval (S e d) (F K g) = 0 := by
  apply faithful L
  apply ((squareEquiv L K V).conjAlgEquiv L).injective
  rw [map_zero]
  rw [← map_F (K := K) L g, ← conjugate L e d, aeval_algHom_apply,
    aeval_map_algebraMap] at h
  change (squareEquiv L K V).conjAlgEquiv L
    (aeval (Module.End.baseChangeHom K L (V ⊗[K] V) (S e d)) (F K g)) = 0 at h
  rw [aeval_algHom_apply] at h
  exact h
#print axioms descend

variable [CharZero L] [∀ b, Nonempty (M b)]
include he hd in
theorem tensor_descent
    (dual : ∀ x, (∑ t, SplitDual17550.pairing I M (E t) x • D t) = x)
    (g : ℕ) (bounds : ∀ b, 2 ≤ Fintype.card (M b) ∧ Fintype.card (M b) ≤ 2*g) :
    aeval (S e d) (F K g) = 0 := by
  have ha : aeval (SplitTensorEval17551.S I M E D) (F L g) = 0 :=
    SplitTensorEval17551.annihilate I M E D dual g bounds
  apply descend e d L g
  apply LinearMap.ext
  intro z
  apply joint I M v
  intro b c
  refine Eq.trans (eval_coords (W := (L ⊗[K] V) ⊗[L] (L ⊗[K] V))
    I M (SL L e d) (SplitTensorEval17551.S I M E D)
    b c (coords I M v b c) (split_action I M e d v E D he hd b c) (F L g) z) ?_
  rw [ha]
  change (0 : Block I M L b c) *ᵥ coords I M v b c z = coords I M v b c 0
  rw [Matrix.zero_mulVec, map_zero]
#print axioms tensor_descent

end
end Q473.TensorDescent17551
