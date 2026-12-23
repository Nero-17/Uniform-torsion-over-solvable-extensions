import Mathlib

namespace Q473.CE74.Swap17671
open scoped TensorProduct
open Polynomial
noncomputable section

variable {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L]
    {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι]

def squareEquiv (K V : Type*) [Field K] [Algebra K L] [AddCommGroup V] [Module K V] :
    L ⊗[K] (V ⊗[K] V) ≃ₗ[L] (L ⊗[K] V) ⊗[L] (L ⊗[K] V) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange K L V V

theorem square_tmul (a : L) (x y : V) :
    squareEquiv L K V (a ⊗ₜ[K] (x ⊗ₜ[K] y)) =
      (a ⊗ₜ[K] x) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] y) := rfl

def S (e d : ι → Module.End K V) : Module.End K (V ⊗[K] V) :=
  ∑ i, TensorProduct.map (e i) (d i)

def SL (e d : ι → Module.End K V) :
    Module.End L ((L ⊗[K] V) ⊗[L] (L ⊗[K] V)) :=
  ∑ i, TensorProduct.map ((e i).baseChange L) ((d i).baseChange L)

theorem intertwine (e d : ι → Module.End K V) (z : L ⊗[K] (V ⊗[K] V)) :
    squareEquiv L K V ((S e d).baseChange L z) = SL L e d (squareEquiv L K V z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul x y =>
      simp only [S, SL, LinearMap.baseChange_tmul, LinearMap.sum_apply, TensorProduct.map_tmul,
        TensorProduct.tmul_sum, map_sum, square_tmul]

theorem conjugate (e d : ι → Module.End K V) :
    (squareEquiv L K V).conjAlgEquiv L ((S e d).baseChange L) = SL L e d := by
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := (squareEquiv L K V).surjective y
  rw [LinearEquiv.conjAlgEquiv_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact intertwine L e d z

theorem transport (e d : ι → Module.End K V) (P : K[X]) (h : aeval (S e d) P = 0) :
    aeval (SL L e d) (P.map (algebraMap K L)) = 0 := by
  have hb : aeval ((S e d).baseChange L) (P.map (algebraMap K L)) = 0 := by
    rw [aeval_map_algebraMap]
    change aeval (Module.End.baseChangeHom K L (V ⊗[K] V) (S e d)) P = 0
    rw [aeval_algHom_apply, h, map_zero]
  rw [← conjugate L e d, aeval_algHom_apply, hb, map_zero]

def F (k : Type*) [Field k] (g : ℕ) : k[X] :=
  X * ∏ m ∈ Finset.Icc 2 (2 * g), (((m : k[X]) * X) ^ 2 - 1)

theorem map_F (g : ℕ) : (F K g).map (algebraMap K L) = F L g := by
  simp only [F, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_natCast, Polynomial.map_one]

theorem annihilator (e d : ι → Module.End K V) (g : ℕ) (h : aeval (S e d) (F K g) = 0) :
    aeval (SL L e d) (F L g) = 0 := by
  simpa only [map_F] using transport L e d (F K g) h

end
end Q473.CE74.Swap17671
