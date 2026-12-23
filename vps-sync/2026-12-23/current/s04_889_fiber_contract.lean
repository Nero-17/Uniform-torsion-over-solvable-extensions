import Mathlib

open scoped TensorProduct
noncomputable section
namespace Q473.Fiber889

universe u
variable {F : Type u} [Field F]
variable {H K : Type u} [AddCommGroup H] [Module F H] [AddCommGroup K] [Module F K]

def pair (h : H ≃ₗ[F] F) (k : K ≃ₗ[F] F) : (H ⊗[F] K) ≃ₗ[F] F :=
  (TensorProduct.congr h k).trans (TensorProduct.lid F F)

@[simp] theorem pair_pure (h : H ≃ₗ[F] F) (k : K ≃ₗ[F] F) (x : H) (y : K) :
    pair h k (x ⊗ₜ[F] y) = h x * k y := by simp [pair]

def dual (h : H ≃ₗ[F] F) : (H →ₗ[F] F) ≃ₗ[F] F where
  toFun f := f (h.symm 1)
  invFun a := a • h.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext x
    have e : h x • h.symm 1 = x := by apply h.injective; simp
    change f (h.symm 1) * h x = f x
    rw [mul_comm, ← smul_eq_mul, ← map_smul, e]
  right_inv a := by simp

def power (F H : Type u) [Field F] [AddCommGroup H] [Module F H] : ℕ → ModuleCat.{u} F
  | 0 => ModuleCat.of F F
  | n+1 => ModuleCat.of F (H ⊗[F] (power F H n))

def coord (h : H ≃ₗ[F] F) : (n : ℕ) → (power F H n) ≃ₗ[F] F
  | 0 => LinearEquiv.refl F F
  | n+1 => pair h (coord h n)

def word (F : Type u) [Field F] {H : Type u} [AddCommGroup H] [Module F H] :
    (n : ℕ) → (Fin n → H) → power F H n
  | 0, _ => (1 : F)
  | n+1, v => v 0 ⊗ₜ[F] word F n (fun i => v i.succ)

theorem coord_word (h : H ≃ₗ[F] F) (n : ℕ) (v : Fin n → H) :
    coord h n (word F n v) = ∏ i, h (v i) := by
  induction n with
  | zero => simp [coord, word] <;> rfl
  | succ n ih =>
    change pair h (coord h n) (v 0 ⊗ₜ[F] word F n (fun i => v i.succ)) = _
    rw [pair_pure, ih, Fin.prod_univ_succ]

def Changes (h h' : H ≃ₗ[F] F) (r : F) := ∀ x, h' x = r * h x

theorem change_exists (h h' : H ≃ₗ[F] F) : ∃ r : F, r ≠ 0 ∧ Changes h h' r := by
  refine ⟨h' (h.symm 1), by simp, ?_⟩
  intro x
  have e : h x • h.symm 1 = x := by apply h.injective; simp
  calc
    h' x = h' (h x • h.symm 1) := congrArg h' e.symm
    _ = _ := by rw [map_smul, smul_eq_mul, mul_comm]

variable {h h' : H ≃ₗ[F] F} {k k' : K ≃ₗ[F] F} {r t : F}

theorem Changes.paired (a : Changes h h' r) (b : Changes k k' t) :
    Changes (pair h k) (pair h' k') (r*t) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [pair_pure, pair_pure, a x, b y]; ring
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]

theorem Changes.powers (a : Changes h h' r) (n : ℕ) :
    Changes (coord h n) (coord h' n) (r^n) := by
  induction n with
  | zero => intro x; simp [coord]
  | succ n ih =>
    rw [pow_succ']
    exact a.paired ih

theorem Changes.duals (a : Changes h h' r) (hr : r ≠ 0) :
    Changes (dual h) (dual h') r⁻¹ := by
  intro f
  have e : h'.symm 1 = r⁻¹ • h.symm 1 := by
    apply h'.injective
    rw [h'.apply_symm_apply, a (r⁻¹ • h.symm 1), map_smul, h.apply_symm_apply, smul_eq_mul,
      mul_one, mul_inv_cancel₀ hr]
  change f (h'.symm 1) = r⁻¹ * f (h.symm 1)
  rw [e, map_smul, smul_eq_mul]

def source (h : H ≃ₗ[F] F) (k : K ≃ₗ[F] F) (a b : ℕ) :=
  pair (pair (coord k a) (dual h)) (pair h (coord (pair (coord h b) (dual k)) a))

def contract (h : H ≃ₗ[F] F) (k : K ≃ₗ[F] F) (a b : ℕ) :=
  (source h k a b).trans (coord h (a*b)).symm

theorem independent (h h' : H ≃ₗ[F] F) (k k' : K ≃ₗ[F] F) (a b : ℕ) :
    contract h k a b = contract h' k' a b := by
  obtain ⟨r,hr,cr⟩ := change_exists h h'
  obtain ⟨t,ht,ct⟩ := change_exists k k'
  have cs := ((ct.powers a).paired (cr.duals hr)).paired
    (cr.paired (((cr.powers b).paired (ct.duals ht)).powers a))
  have scalar : t^a * r⁻¹ * (r * (r^b * t⁻¹)^a) = r^(a*b) := by
    rw [mul_pow, inv_pow, ← pow_mul, Nat.mul_comm b a]
    field_simp
  apply LinearEquiv.ext
  intro z
  apply (coord h' (a*b)).injective
  rw [cr.powers (a*b) (contract h k a b z)]
  change r^(a*b) * coord h (a*b) ((coord h (a*b)).symm (source h k a b z)) =
    coord h' (a*b) ((coord h' (a*b)).symm (source h' k' a b z))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, ← scalar]
  exact (cs z).symm

theorem ordered {L : Type*} (h : H ≃ₗ[F] F) (k : K ≃ₗ[F] F) (a b : ℕ)
    (s : (power F K a) ⊗[F] (H →ₗ[F] F)) (x : H)
    (g : L → (power F H b) ⊗[F] (K →ₗ[F] F)) (w : Fin a → L) :
    coord h (a*b) (contract h k a b (s ⊗ₜ[F] (x ⊗ₜ[F] word F a (fun i => g (w i))))) =
      pair (coord k a) (dual h) s * h x *
        ∏ i, pair (coord h b) (dual k) (g (w i)) := by
  simp [contract, source, coord_word, mul_assoc]

end Q473.Fiber889
