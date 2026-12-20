import Mathlib

namespace Q473.Volume

open scoped Classical
open Fin.CommRing in
theorem branch_orbit_sheets {I C D : Type} [Fintype I]
    (branch : I → C) (deg : C → ℕ)
    (count : ∀ c, Fintype.card {i // branch i = c} = deg c)
    {e : ℕ} [NeZero e] (b : I × Fin e ≃ D) (σ : Equiv.Perm D)
    (step : ∀ i (j : Fin e), σ (b (i,j)) = b (i,j+1)) :
    ∃ E : (Σ c, Fin e × Fin (deg c)) ≃ D,
      (∀ c j k, σ (E ⟨c,j,k⟩) = E ⟨c,j+1,k⟩) ∧
      ∀ c j k, branch (b.symm (E ⟨c,j,k⟩)).1 = c := by
  let r := fun c => (Fintype.equivFinOfCardEq (count c)).symm
  let a : (Σ c, Fin e × Fin (deg c)) ≃ I × Fin e :=
    { toFun := fun p => ((r p.1 p.2.2).val, p.2.1)
      invFun := fun p => ⟨branch p.1, p.2, (r (branch p.1)).symm ⟨p.1,rfl⟩⟩
      left_inv := by
        rintro ⟨c,j,k⟩
        change (⟨branch (r c k).val, j,
          (r (branch (r c k).val)).symm ⟨(r c k).val,rfl⟩⟩ :
          Σ c, Fin e × Fin (deg c)) = ⟨c,j,k⟩
        generalize h : r c k = t
        obtain ⟨i,hi⟩ := t
        subst c
        have hk := congrArg (r (branch i)).symm h
        rw [Equiv.symm_apply_apply] at hk
        simp only [← hk]
      right_inv := by
        rintro ⟨i,j⟩
        simp }
  refine ⟨a.trans b, ?_, ?_⟩
  · intro c j k
    exact step (r c k).val j
  · intro c j k
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (r c k).property

end Q473.Volume
