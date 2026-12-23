import Mathlib

namespace Q473.CE74.Roots1080
open Matrix
noncomputable section

variable {K : Type*} [Field K] {n : ℕ} {σ τ : Type*}
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

/-- The coefficient index is the power, in ascending order. -/
def transform (M : Matrix (Fin n) (Fin n) K) (v : Fin n → R) : Fin n → R :=
  (M.map (algebraMap K R)) *ᵥ v

theorem transform_cancel (M N : Matrix (Fin n) (Fin n) K) (h : M * N = 1)
    (v : Fin n → R) : transform M (transform N v) = v := by
  unfold transform
  rw [mulVec_mulVec, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _),
    one_mulVec]

theorem transform_base (φ : R →ₐ[K] S) (M : Matrix (Fin n) (Fin n) K)
    (v : Fin n → R) : φ ∘ transform M v = transform M (φ ∘ v) := by
  funext i
  simp [transform, Matrix.mulVec, dotProduct, map_sum, φ.commutes]

variable (r : Fin n → K) (P : τ → MvPolynomial σ K)

def values (x : σ → Fin n → R) (i : Fin n) (a : σ) : R :=
  transform (vandermonde r) (x a) i

def equations (x : σ → Fin n → R) (t : τ) (i : Fin n) : R :=
  MvPolynomial.aeval (values r x i) (P t)

/-- Interpolation gives the unique degree < n representative of each equation. -/
def remainder (x : σ → Fin n → R) (t : τ) : Fin n → R :=
  transform (vandermonde r)⁻¹ (equations r P x t)

theorem remainder_base (φ : R →ₐ[K] S) (x : σ → Fin n → R) (t : τ) :
    φ ∘ remainder r P x t = remainder r P (fun a => φ ∘ x a) t := by
  unfold remainder
  rw [transform_base]
  apply congrArg (transform (vandermonde r)⁻¹)
  funext i
  have h : φ.comp (MvPolynomial.aeval (values r x i)) =
      MvPolynomial.aeval (values r (fun a => φ ∘ x a) i) := by
    ext a
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact congrFun (transform_base φ (vandermonde r) (x a)) i
  exact DFunLike.congr_fun h (P t)

variable (hr : Function.Injective r)
include hr

theorem det_unit : IsUnit (vandermonde r).det :=
  isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hr)

theorem recover (x : σ → Fin n → R) (t : τ) :
    transform (vandermonde r) (remainder r P x t) = equations r P x t :=
  transform_cancel _ _ (Matrix.mul_nonsing_inv _ (det_unit r hr)) _

theorem vanishing (x : σ → Fin n → R) :
    (∀ t, remainder r P x t = 0) ↔
    ∀ i t, MvPolynomial.aeval (values r x i) (P t) = 0 := by
  constructor
  · intro h i t
    change equations r P x t i = 0
    rw [← recover r P hr x t, h t]
    simp [transform]
  · intro h t
    have hz : equations r P x t = 0 := funext fun i => h i t
    rw [remainder, hz]
    simp [transform]

def interpolate (y : Fin n → σ → R) (a : σ) : Fin n → R :=
  transform (vandermonde r)⁻¹ (fun i => y i a)

theorem values_interpolate (y : Fin n → σ → R) :
    values r (interpolate r y) = y := by
  funext i a
  exact congrFun (transform_cancel _ _ (Matrix.mul_nonsing_inv _ (det_unit r hr))
    (fun j => y j a)) i

/-- Functor of points, including nonreduced test rings. -/
def chartEquiv (h : Function.Injective r) (B : Type*) [CommRing B] [Algebra K B] :
    {x : σ → Fin n → B // ∀ t, remainder r P x t = 0} ≃
    (Fin n → {y : σ → B // ∀ t, MvPolynomial.aeval y (P t) = 0}) where
  toFun x i := ⟨values r x.val i, (vanishing r P h x.val).mp x.property i⟩
  invFun y := ⟨interpolate r (fun i => (y i).val), by
    apply (vanishing r P h _).mpr
    rw [values_interpolate r h]
    exact fun i => (y i).property⟩
  left_inv x := by
    apply Subtype.ext
    funext a
    exact transform_cancel _ _ (Matrix.nonsing_inv_mul _ (det_unit r h)) (x.val a)
  right_inv y := by
    funext i
    apply Subtype.ext
    exact congrFun (values_interpolate r h (fun j => (y j).val)) i

end
end Q473.CE74.Roots1080
