import s04_879_fiber_nonzero
import s04_879_2_conditional

noncomputable section
namespace Q473.Frame879

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (k : Type*) [Field k] [Algebra R k]

def eval (E : M ≃ₗ[R] R) : M →ₗ[R] k :=
  (Algebra.linearMap R k).comp E.toLinearMap

theorem eval_ne_zero (E : M ≃ₗ[R] R) : eval k E ≠ 0 := by
  intro h
  have hh := LinearMap.congr_fun h (E.symm 1)
  change algebraMap R k (E (E.symm 1)) = 0 at hh
  rw [E.apply_symm_apply, map_one] at hh
  exact one_ne_zero hh

lemma coordinate (E F : M ≃ₗ[R] R) (m : M) :
    F m = F (E.symm 1) * E m := by
  have h : E m • E.symm 1 = m := by
    apply E.injective
    rw [map_smul, E.apply_symm_apply, smul_eq_mul, mul_one]
  calc
    F m = F (E m • E.symm 1) := congrArg F h.symm
    _ = _ := by rw [map_smul, smul_eq_mul, mul_comm]

def transition (E F : M ≃ₗ[R] R) : Rˣ where
  val := F (E.symm 1)
  inv := E (F.symm 1)
  val_inv := (coordinate E F (F.symm 1)).symm.trans (F.apply_symm_apply 1)
  inv_val := (coordinate F E (E.symm 1)).symm.trans (E.apply_symm_apply 1)

theorem change_eval (E F : M ≃ₗ[R] R) (m : M) :
    eval k F m = algebraMap R k (transition E F : R) * eval k E m := by
  change algebraMap R k (F m) = algebraMap R k (F (E.symm 1)) * algebraMap R k (E m)
  rw [coordinate E F m, map_mul]

variable {J : Type*}

theorem change_column (E F : M ≃ₗ[R] R) (t : J → M) :
    (fun j => eval k F (t j)) =
      fun j => algebraMap R k (transition E F : R) * eval k E (t j) :=
  funext fun j => change_eval k E F (t j)

theorem common_index [Finite J] (E : M ≃ₗ[R] R) (t : J → M)
    (ht : Submodule.span R (Set.range t) = ⊤) :
    ∃ j, eval k E (t j) ≠ 0 ∧ ∀ F : M ≃ₗ[R] R, eval k F (t j) ≠ 0 := by
  obtain ⟨j, hj, hu⟩ := Fiber879.exists_generator_nonzero_in_every_frame
    t ht (eval k E) (eval_ne_zero k E)
  refine ⟨j, hj, fun F => ?_⟩
  rw [change_eval k E F]
  exact hu (Units.map (algebraMap R k).toMonoidHom (transition E F))

open Q473.CE74.Height879

theorem frame_slots {I V : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (E : M ≃ₗ[R] R) (t : J → M) (ht : Submodule.span R (Set.range t) = ⊤)
    (v : V → AbsoluteValue k ℝ) (weight : V → ℝ) (b : ℕ) (x : I → k)
    (hx : ∃ i, x i ≠ 0) :
    let T := fun j => eval k E (t j)
    ∀ a : Fin 2,
      (∀ w, 0 < maximum (v w) (slots b x T a).1 ∧
        0 < maximum (v w) (slots b x T a).2) ∧
      height v weight (slots b x T a).1 - height v weight (slots b x T a).2 =
        (b : ℝ) * height v weight x - height v weight T := by
  obtain ⟨j, hj, _⟩ := common_index k E t ht
  exact both_slots v weight b x (fun i => eval k E (t i)) hx ⟨j, hj⟩

end Q473.Frame879
