import s04_889_chart_basis
import s04_889_fiber_contract

noncomputable section
open Module TensorProduct
open scoped TensorProduct

namespace Q473.TensorTransport889
open Fiber889

universe u
variable {F H K : Type u} [Field F] [AddCommGroup H] [Module F H]
  [AddCommGroup K] [Module F K]

def scalar (b : Basis Unit F H) : H ≃ₗ[F] F :=
  b.repr.trans (Finsupp.uniqueLinearEquiv F F ())

/-- Assemble an indexed tensor into the recursive tensor product. -/
def assemble (b : Basis Unit F H) (d : ℕ) :
    TensorPower F d H ≃ₗ[F] power F H d :=
  ((Basis.piTensorProduct (fun _ : Fin d => b)).repr.trans
    (Finsupp.uniqueLinearEquiv F F (fun _ => ()))).trans (coord (scalar b) d).symm

theorem assemble_pure (b : Basis Unit F H) (d : ℕ) (f : Fin d → H) :
    assemble b d (PiTensorProduct.tprod F f) = word F d f := by
  apply (coord (scalar b) d).injective
  change coord (scalar b) d ((coord (scalar b) d).symm
    ((Basis.piTensorProduct (fun _ : Fin d => b)).repr
      (PiTensorProduct.tprod F f) (fun _ => ()))) = _
  rw [LinearEquiv.apply_symm_apply, Basis.piTensorProduct_repr_tprod_apply, coord_word] <;> rfl

/-- Equality on pure tensors determines the inverse on the whole tensor power,
including the empty tensor product. -/
theorem assemble_unique (b c : Basis Unit F H) (d : ℕ) :
    assemble b d = assemble c d := by
  apply LinearEquiv.ext
  intro z
  refine PiTensorProduct.induction_on z ?_ ?_
  · intro r f
    rw [map_smul, map_smul, assemble_pure, assemble_pure]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

def E (line : Nonempty (Basis Unit F H)) (d : ℕ) :
    power F H d ≃ₗ[F] TensorPower F d H :=
  (assemble (Classical.choice line) d).symm

theorem E_from_any_basis (line : Nonempty (Basis Unit F H)) (b : Basis Unit F H)
    (d : ℕ) : E line d = (assemble b d).symm :=
  congrArg LinearEquiv.symm (assemble_unique (Classical.choice line) b d)

theorem coordinate (line : Nonempty (Basis Unit F H)) (b : Basis Unit F H)
    (d : ℕ) (v : power F H d) (k : Fin d → Unit) :
    (Basis.piTensorProduct (fun _ : Fin d => b)).repr (E line d v) k =
      coord (scalar b) d v := by
  have h : assemble b d (E line d v) = v := by
    rw [E_from_any_basis line b, LinearEquiv.apply_symm_apply]
  have e := congrArg (coord (scalar b) d) h
  change coord (scalar b) d ((coord (scalar b) d).symm
    ((Basis.piTensorProduct (fun _ : Fin d => b)).repr (E line d v)
      (fun _ => ()))) = coord (scalar b) d v at e
  rw [LinearEquiv.apply_symm_apply] at e
  rw [Subsingleton.elim k (fun _ : Fin d => ())]
  exact e

/-- Fibre coordinates only. The same chart works simultaneously for every
coordinate and every ordered list of generators. -/
theorem normalized_products {I L : Type*} (b : Basis Unit F H)
    (x : I → H) (j : I) (hj : x j ≠ 0) (κ : K ≃ₗ[F] F) (a r : ℕ)
    (s : (power F K a) ⊗[F] (H →ₗ[F] F))
    (g : L → (power F H r) ⊗[F] (K →ₗ[F] F)) :
    ∃ c : Basis Unit F H, c () = x j ∧ IsUnit (b.repr (x j) ()) ∧
      ∀ (i : I) (w : Fin a → L) (k : Fin (a*r) → Unit),
        (Basis.piTensorProduct (fun _ : Fin (a*r) => c)).repr
          (E (F := F) (H := H) ⟨b⟩ (a*r)
            (contract (scalar b) κ a r
              (s ⊗ₜ[F] (x i ⊗ₜ[F] word F a (fun t => g (w t)))))) k =
        (pair (coord κ a) (dual (scalar b)) s * b.repr (x i) () *
          ∏ t, pair (coord (scalar b) r) (dual κ) (g (w t))) /
            (b.repr (x j) ()) ^ (a*r) := by
  obtain ⟨c, hcx, hu, _, _, hc⟩ := CE74.Chart889.chart_basis b x j hj
  refine ⟨c, hcx, hu, ?_⟩
  intro i w k
  rw [hc, coordinate, ordered] <;> rfl

end Q473.TensorTransport889
