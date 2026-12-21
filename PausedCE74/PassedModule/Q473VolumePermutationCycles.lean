import Mathlib
namespace Q473Plus.Cad
open scoped Classical
open Fin.CommRing in
theorem volume_permutation_actual_cycles {D : Type} [Fintype D] (σ : Equiv.Perm D) :
    ∃ (C : Type) (_ : Fintype C) (e : C → ℕ) (_ : ∀ c, NeZero (e c))
      (E : (Σ c, Fin (e c) × Fin 1) ≃ D),
      (∀ c j k, σ (E ⟨c,j,k⟩) = E ⟨c,j+1,k⟩) ∧
      ∀ c (a : ℕ), 0 < a → (σ ^ a) (E ⟨c,0,0⟩) = E ⟨c,0,0⟩ → e c ≤ a := by
  let orbit (x : D) := Set.range (fun n : ℕ => (σ ^ n) x)
  let C := Set.range orbit
  letI : Fintype C := Fintype.ofFinite _
  have ret (x : D) : ∃ n : ℕ, 0 < n ∧ (σ ^ n) x = x :=
    ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; rfl⟩
  have stable (x : D) (a : ℕ) : orbit ((σ ^ a) x) = orbit x := by
    ext y
    constructor
    · rintro ⟨b,rfl⟩
      refine ⟨b+a, ?_⟩
      change (σ ^ (b+a)) x = (σ ^ b) ((σ ^ a) x)
      rw [pow_add, Equiv.Perm.mul_apply]
    · rintro ⟨b,rfl⟩
      obtain ⟨t,ht,hr⟩ := ret x
      have h : (σ ^ (t*a)) x = x := by
        rw [pow_mul]
        induction a with
        | zero => simp
        | succ a ih => rw [pow_succ, Equiv.Perm.mul_apply, hr, ih]
      refine ⟨b+t*a-a, ?_⟩
      change (σ ^ (b+t*a-a)) ((σ ^ a) x) = (σ ^ b) x
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by nlinarith),
        pow_add, Equiv.Perm.mul_apply, h]
  choose rep hrep using fun c : C => c.property
  let e (c : C) := Nat.find (ret (rep c))
  have spec (c : C) : 0 < e c ∧ (σ ^ e c) (rep c) = rep c := Nat.find_spec (ret (rep c))
  letI inst : ∀ c, NeZero (e c) := fun c => ⟨(spec c).1.ne'⟩
  have reduce (c : C) (a : ℕ) : (σ ^ (a % e c)) (rep c) = (σ ^ a) (rep c) := by
    have h (b : ℕ) : (σ ^ (e c * b)) (rep c) = rep c := by
      rw [pow_mul]
      induction b with
      | zero => simp
      | succ b ih => rw [pow_succ, Equiv.Perm.mul_apply, (spec c).2, ih]
    conv => rhs; rw [← Nat.mod_add_div a (e c), pow_add, Equiv.Perm.mul_apply, h]
  let f : (Σ c, Fin (e c) × Fin 1) → D := fun z => (σ ^ z.2.1.val) (rep z.1)
  have inj : Function.Injective f := by
    rintro ⟨c,j,k⟩ ⟨d,l,m⟩ h
    change (σ ^ j.val) (rep c) = (σ ^ l.val) (rep d) at h
    have cd : c = d := Subtype.ext (by
      rw [← hrep c, ← hrep d, ← stable (rep c) j.val, ← stable (rep d) l.val, h])
    subst d
    have lt (u v : Fin (e c)) (hu : u.val < v.val)
        (hv : (σ ^ u.val) (rep c) = (σ ^ v.val) (rep c)) : False := by
      have fix : (σ ^ (v.val-u.val)) (rep c) = rep c := by
        apply (σ ^ u.val).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hu.le, hv]
      have bound : e c ≤ v.val-u.val := Nat.find_min' (ret (rep c)) ⟨by omega,fix⟩
      omega
    have jl : j = l := Fin.ext (by
      rcases lt_trichotomy j.val l.val with a|a|a
      · exact (lt j l a h).elim
      · exact a
      · exact (lt l j a h.symm).elim)
    subst l
    rw [Subsingleton.elim k m]
  have sur : Function.Surjective f := by
    intro x
    let c : C := ⟨orbit x, x, rfl⟩
    have hx : x ∈ orbit (rep c) := by
      rw [hrep c]
      exact ⟨0, by simp⟩
    obtain ⟨a,ha⟩ := hx
    exact ⟨⟨c,⟨a % e c,Nat.mod_lt _ (spec c).1⟩,0⟩,(reduce c a).trans ha⟩
  refine ⟨C, inferInstance, e, inst, Equiv.ofBijective f ⟨inj,sur⟩, ?_, ?_⟩
  · intro c j k
    change σ ((σ ^ j.val) (rep c)) = (σ ^ (j+1).val) (rep c)
    have hj : (j+1).val = (j.val+1) % e c := by simp [Fin.val_add, Nat.add_mod_mod]
    rw [hj, reduce, pow_succ', Equiv.Perm.mul_apply]
  · intro c a ha h
    change (σ ^ a) ((σ ^ (0 : Fin (e c)).val) (rep c)) =
      (σ ^ (0 : Fin (e c)).val) (rep c) at h
    simp at h
    exact Nat.find_min' (ret (rep c)) ⟨ha,h⟩
end Q473Plus.Cad
