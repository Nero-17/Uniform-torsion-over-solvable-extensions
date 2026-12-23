import Mathlib

noncomputable section
open TensorProduct
namespace Q473.Cech2832

variable {k K : Type*} [Field k] [Field K]

private def transport {X Y X' Y' : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
    [Module K X] [Module K Y] [Module K X'] [Module K Y']
    (f : X →ₗ[K] Y) (g : X' →ₗ[K] Y')
    (e : X ≃ₗ[K] X') (d : Y ≃ₗ[K] Y')
    (h : ∀ x, g (e x) = d (f x)) : LinearMap.ker f ≃ₗ[K] LinearMap.ker g where
  toFun x := ⟨e x.val, LinearMap.mem_ker.mpr (by
    rw [h, LinearMap.mem_ker.mp x.property, map_zero])⟩
  invFun y := ⟨e.symm y.val, LinearMap.mem_ker.mpr (by
    apply d.injective
    rw [← h, e.apply_symm_apply, LinearMap.mem_ker.mp y.property, map_zero])⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' a x := Subtype.ext (map_smul e a x.val)

variable {ι : Type*} {M : ι → Type*} {N : ι × ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module k (N j)]
    (r : ∀ j : ι × ι, M j.1 →ₗ[k] N j) (s : ∀ j : ι × ι, M j.2 →ₗ[k] N j)

def delta : (∀ i, M i) →ₗ[k] (∀ j, N j) :=
  LinearMap.pi fun j =>
    (r j).comp (LinearMap.proj j.1) - (s j).comp (LinearMap.proj j.2)

variable (K) [Algebra k K]

def deltaK : (∀ i, K ⊗[k] M i) →ₗ[K] (∀ j, K ⊗[k] N j) :=
  LinearMap.pi fun j =>
    (AlgebraTensorModule.lTensor K K (r j)).comp (LinearMap.proj j.1) -
    (AlgebraTensorModule.lTensor K K (s j)).comp (LinearMap.proj j.2)

variable [Fintype ι] [DecidableEq ι]

theorem square (x : K ⊗[k] (∀ i, M i)) :
    deltaK K r s (piRight k K K M x) =
    piRight k K K N (AlgebraTensorModule.lTensor K K (delta r s) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a x =>
    funext j
    change a ⊗ₜ[k] (r j (x j.1)) - a ⊗ₜ[k] (s j (x j.2)) =
      a ⊗ₜ[k] (r j (x j.1) - s j (x j.2))
    exact (TensorProduct.tmul_sub _ _ _).symm

def comparison :
    (K ⊗[k] LinearMap.ker (delta r s)) ≃ₗ[K] LinearMap.ker (deltaK K r s) :=
  (LinearMap.tensorKerEquiv K K (delta r s)).trans
    (transport _ _ (piRight k K K M) (piRight k K K N) (square K r s))

theorem component (a : K) (x : LinearMap.ker (delta r s)) (i : ι) :
    (comparison K r s (a ⊗ₜ[k] x)).val i = a ⊗ₜ[k] (x.val i) := rfl

end Q473.Cech2832
