import Q473VolumeKernelSheets
import Q473VolumeBranchOrbit

namespace Q473Plus.Cad
open scoped Classical
open Fin.CommRing in
theorem rayThreeKernel_branch_step {ι W C : Type} [Fintype ι] [AddCommGroup W]
    (ρ : Multiplicative W →* ((ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)))
    (v : W) [NeZero (orderOf (ρ (Multiplicative.ofAdd v)))]
    [Finite (W ⧸ rayThreeKernel ρ)]
    (branch : W ⧸ rayThreeKernel ρ → C)
    (same : ∀ x, branch (x + QuotientAddGroup.mk v) = branch x) :
    let e := orderOf (ρ (Multiplicative.ofAdd v))
    ∃ (deg : C → ℕ) (E : (Σ c, Fin e × Fin (deg c)) ≃ (W ⧸ rayThreeKernel ρ)),
      (∀ c j k, E ⟨c,j,k⟩ + QuotientAddGroup.mk v = E ⟨c,j+1,k⟩) ∧
      ∀ c j k, branch (E ⟨c,j,k⟩) = c := by
  classical
  let e := orderOf (ρ (Multiplicative.ofAdd v))
  have he : e ≠ 0 := NeZero.ne _
  obtain ⟨I,b,_,hs⟩ := rayThreeKernel_all_sheets ρ v he
  letI : Finite I := Finite.of_injective (fun i : I => b (i,0))
    (fun _ _ h => congrArg Prod.fst (b.injective h))
  letI : Fintype I := Fintype.ofFinite _
  let tag : I → C := fun i => branch (b (i,0))
  let deg : C → ℕ := fun c => Fintype.card {i // tag i = c}
  let σ : Equiv.Perm (W ⧸ rayThreeKernel ρ) := Equiv.addRight (QuotientAddGroup.mk v)
  have step (i : I) (j : Fin e) : σ (b (i,j)) = b (i,j+1) := by
    have h : (⟨(j.val+1)%e, Nat.mod_lt _ (Nat.pos_of_ne_zero he)⟩ : Fin e) = j+1 := by
      apply Fin.ext
      simp [Fin.val_add, Fin.val_one, Nat.add_mod_mod]
    rw [← h]
    exact (hs i j).symm
  have const (i : I) (j : Fin e) : branch (b (i,j)) = tag i := by
    have aux : ∀ n : ℕ, branch (b (i,(n : Fin e))) = tag i := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero]; rfl
      | succ n ih =>
        rw [Nat.cast_succ, ← step]
        exact (same _).trans ih
    have hj : (j.val : Fin e) = j := by
      apply Fin.ext
      simp [Nat.mod_eq_of_lt j.isLt]
    simpa only [hj] using aux j.val
  obtain ⟨E,rot,lab⟩ := Q473.Volume.branch_orbit_sheets tag deg (fun _ => rfl) b σ step
  refine ⟨deg,E,rot,?_⟩
  intro c j k
  have h := const (b.symm (E ⟨c,j,k⟩)).1 (b.symm (E ⟨c,j,k⟩)).2
  simp only [Prod.mk.eta, Equiv.apply_symm_apply] at h
  exact h.trans (lab c j k)

end Q473Plus.Cad

