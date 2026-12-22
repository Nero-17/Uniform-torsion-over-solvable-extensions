import TowerBranches

namespace Q473Plus.Cad
open Fin.CommRing

private theorem cycle_reduce {S : Type} (p : Equiv.Perm S) (a : S)
    (e : ℕ) (he : 0 < e) (ret : (p ^ e) a = a) (t : ℕ) :
    (p ^ t) a = (p ^ (t % e)) a := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < e
    · rw [Nat.mod_eq_of_lt ht]
    have le : e ≤ t := by omega
    calc
      (p ^ t) a = (p ^ (t - e) * p ^ e) a := by
        rw [← pow_add, Nat.sub_add_cancel le]
      _ = (p ^ (t - e)) a := by rw [Equiv.Perm.mul_apply, ret]
      _ = (p ^ ((t - e) % e)) a := ih _ (by omega)
      _ = (p ^ (t % e)) a := by rw [← Nat.mod_eq_sub_mod le]

private theorem cycle_inj {S : Type} (p : Equiv.Perm S) (a : S)
    (e : ℕ) (first : ∀ t, 0 < t → t < e → (p ^ t) a ≠ a)
    {i j : ℕ} (hi : i < e) (hj : j < e) (h : (p ^ i) a = (p ^ j) a) :
    i = j := by
  have aux : ∀ u v : ℕ, u < v → v < e → (p ^ u) a ≠ (p ^ v) a := by
    intro u v huv hv heq
    apply first (v-u) (by omega) (by omega)
    apply (p ^ u).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le huv.le, heq]
  exact le_antisymm (le_of_not_gt (fun lt => aux j i lt hi h.symm))
    (le_of_not_gt (fun lt => aux i j lt hj h))

theorem tower_vol24_cycle {S C : Type} (p : Equiv.Perm S)
    (e deg : C → ℕ) [∀ x, NeZero (e x)] (a : ∀ x, Fin (deg x) → S)
    (ret : ∀ x k, (p ^ e x) (a x k) = a x k)
    (first : ∀ x k t, 0 < t → t < e x → (p ^ t) (a x k) ≠ a x k)
    (sep : ∀ x k y l i j, (p ^ (i : ℕ)) (a x k) = (p ^ (j : ℕ)) (a y l) →
      (⟨x,k⟩ : Σ z, Fin (deg z)) = ⟨y,l⟩)
    (cover : ∀ s : S, ∃ x k, ∃ t : ℕ, (p ^ t) (a x k) = s) :
    ∃ E : (Σ x, Fin (e x) × Fin (deg x)) ≃ S,
      ∀ x j k, p (E ⟨x,j,k⟩) = E ⟨x,j+1,k⟩ := by
  let f : (Σ x, Fin (e x) × Fin (deg x)) → S :=
    fun u => (p ^ u.2.1.val) (a u.1 u.2.2)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x,i,k⟩ ⟨y,j,l⟩ h
      change (p ^ i.val) (a x k) = (p ^ j.val) (a y l) at h
      have hs := sep x k y l i.val j.val h
      obtain ⟨rfl, hk⟩ := Sigma.mk.inj hs
      cases eq_of_heq hk
      have hij : i = j := Fin.ext (cycle_inj p _ _ (first x k) i.isLt j.isLt h)
      cases hij
      rfl
    · intro s
      obtain ⟨x,k,t,ht⟩ := cover s
      have pos := Nat.pos_of_ne_zero (NeZero.ne (e x))
      exact ⟨⟨x,⟨t % e x, Nat.mod_lt _ pos⟩,k⟩,
        (cycle_reduce p _ _ pos (ret x k) t).symm.trans ht⟩
  refine ⟨Equiv.ofBijective f bij, ?_⟩
  intro x j k
  change p ((p ^ j.val) (a x k)) = (p ^ (j+1).val) (a x k)
  have cast : ((↑(j.val+1) : Fin (e x))) = j + 1 := by
    have jj : (↑j.val : Fin (e x)) = j := by
      apply Fin.ext
      rw [Fin.val_natCast, Nat.mod_eq_of_lt j.isLt]
    rw [Nat.cast_add, Nat.cast_one, jj]
  rw [← cast, Fin.val_natCast, ← cycle_reduce p _ _ (Nat.pos_of_ne_zero (NeZero.ne (e x))) (ret x k),
    pow_succ', Equiv.Perm.mul_apply]

#print axioms tower_vol24_cycle
end Q473Plus.Cad
