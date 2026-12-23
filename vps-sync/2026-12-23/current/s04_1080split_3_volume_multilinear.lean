import Mathlib

namespace Q473.Cotangent1080

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {I : Type*} [Fintype I] (d : I → ℕ)
  (D : ∀ i, V →ₗ[K] (Fin (d i) → K))

/-- In frames at the generic point, evaluate the tensor of pulled-back
volume forms on a block of tangent vectors for each projection. -/
noncomputable def volume (u : ∀ i, Fin (d i) → V) : K :=
  ∏ i, Matrix.det (Matrix.of fun a b : Fin (d i) => D i (u i b) a)

noncomputable section

abbrev Slots := Σ i, Fin (d i)

def block (m : Slots d → V) (i : I) : Matrix (Fin (d i)) (Fin (d i)) K :=
  Matrix.of fun a b => D i (m ⟨i,b⟩) a

theorem split_update [DecidableEq I] [DecidableEq (Slots d)] (m : Slots d → V)
    (i : I) (j : Fin (d i)) (x : V) :
    volume d D (fun k b => Function.update m ⟨i,j⟩ x ⟨k,b⟩) =
      ((block d D m i).updateCol j (D i x)).det *
        ∏ k ∈ Finset.univ.erase i, (block d D m k).det := by
  change (∏ k, (block d D (Function.update m ⟨i,j⟩ x) k).det) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · apply congrArg Matrix.det
    ext a b
    by_cases h : b = j
    · subst b
      simp [block, Matrix.updateCol_apply]
    · have ne : (⟨i,b⟩ : Slots d) ≠ ⟨i,j⟩ := by
        intro e
        cases e
        exact h rfl
      simp [block, Matrix.updateCol_apply, h, Function.update_of_ne ne]
  · apply Finset.prod_congr rfl
    intro k hk
    apply congrArg Matrix.det
    ext a b
    have ne : (⟨k,b⟩ : Slots d) ≠ ⟨i,j⟩ :=
      fun e => (Finset.mem_erase.mp hk).1 (congrArg Sigma.fst e)
    simp [block, Function.update_of_ne ne]

def volumeMap : MultilinearMap (RingHom.id K) (fun _ : Slots d => V) K where
  toFun m := volume d D (fun i b => m ⟨i,b⟩)
  map_update_add' := by
    intro inst m p x y
    classical
    obtain ⟨i,j⟩ := p
    rw [split_update, split_update, split_update, map_add, Matrix.det_updateCol_add,
      add_mul]
  map_update_smul' := by
    intro inst m p c x
    classical
    obtain ⟨i,j⟩ := p
    rw [split_update, split_update, map_smul, Matrix.det_updateCol_smul]
    simp [mul_assoc, smul_eq_mul]

theorem volumeMap_apply (m : Slots d → V) :
    volumeMap d D m = volume d D (fun i b => m ⟨i,b⟩) := rfl

theorem slots_card : Fintype.card (Slots d) = ∑ i, d i := by
  simp [Slots, Fintype.card_sigma]

end
end Q473.Cotangent1080
