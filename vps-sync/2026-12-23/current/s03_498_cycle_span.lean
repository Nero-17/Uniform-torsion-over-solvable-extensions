import Mathlib

namespace Q473.Cycle498

def basis {n : ℕ} (R : Type*) [CommRing R] (i j : Fin n) : R :=
  if i = j then 1 else 0

theorem cycle_span {R : Type*} [CommRing R] {n t : ℕ}
    (hn : 3 ≤ n) (ht : Nat.Coprime t n) (v : Fin n → R)
    (hv : ∑ i, v i = 0) :
    v ∈ Submodule.span R (Set.range (fun i : Fin n =>
      basis R i - basis R ⟨(i.val + t) % n, Nat.mod_lt _ (by omega)⟩)) := by
  have hn' : 0 < n := by omega
  letI : NeZero n := ⟨by omega⟩
  let step := fun i : Fin n => (⟨(i.val + t) % n, Nat.mod_lt _ hn'⟩ : Fin n)
  let p := fun k : ℕ => (⟨(k * t) % n, Nat.mod_lt _ hn'⟩ : Fin n)
  let M := Submodule.span R (Set.range (fun i : Fin n => basis R i - basis R (step i)))
  change v ∈ M
  have path (k : ℕ) : basis R (p k) - basis R (p 0) ∈ M := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he : step (p k) = p (k + 1) := by
        apply Fin.ext
        change ((k * t) % n + t) % n = ((k + 1) * t) % n
        rw [Nat.mod_add_mod, Nat.add_mul, one_mul]
      have edge : basis R (p k) - basis R (step (p k)) ∈ M :=
        Submodule.subset_span (Set.mem_range_self (p k))
      rw [he] at edge
      convert M.sub_mem ih edge using 1
      abel
  have reach (i : Fin n) : ∃ k, p k = i := by
    let u := ZMod.unitOfCoprime t ht
    let z : ZMod n := (i.val : ZMod n) * ↑(u⁻¹)
    have hz : ((z.val * t : ℕ) : ZMod n) = (i.val : ZMod n) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      change (i.val : ZMod n) * ↑(u⁻¹) * ↑u = _
      simp [mul_assoc]
    refine ⟨z.val, Fin.ext ?_⟩
    change z.val * t % n = i.val
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt] using congrArg ZMod.val hz
  have repr : ∑ i, v i • (basis R i - basis R (p 0)) = v := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hv, zero_smul, sub_zero]
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, basis]
  rw [← repr]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨k, hk⟩ := reach i
  exact M.smul_mem _ (hk ▸ path k : basis R i - basis R (p 0) ∈ M)

end Q473.Cycle498
