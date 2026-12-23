import s04_1080split_2_pair_b

namespace Q473.X1080.Cartier

variable {Y H ι : Type*} [CommGroup H] {W : Y → Submonoid H}

theorem QLin.mul {A B C D : Y → H} (h : QLin W A B) (k : QLin W C D) :
    QLin W (A * C) (B * D) := by
  obtain ⟨m, hm, f, hf⟩ := h
  obtain ⟨n, hn, g, hg⟩ := k
  refine ⟨m * n, Nat.mul_pos hm hn, f ^ n * g ^ m, fun y => ?_⟩
  have eqn : ((A * C) y / (B * D) y) ^ (m * n) / (f ^ n * g ^ m) =
      ((A y / B y) ^ m / f) ^ n * ((C y / D y) ^ n / g) ^ m := by
    simp only [Pi.mul_apply, div_pow, mul_pow, ← pow_mul, Nat.mul_comm n m]
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
  rw [eqn]
  constructor
  · exact (W y).mul_mem ((W y).pow_mem (hf y).1 n) ((W y).pow_mem (hg y).1 m)
  · rw [mul_inv_rev, ← inv_pow, ← inv_pow]
    exact (W y).mul_mem ((W y).pow_mem (hg y).2 m) ((W y).pow_mem (hf y).2 n)

theorem qlin_prod (s : Finset ι) (D E : ι → Y → H)
    (h : ∀ i ∈ s, QLin W (D i) (E i)) :
    QLin W (∏ i ∈ s, D i) (∏ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact ⟨1, Nat.one_pos, 1, fun y => by simp⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Q473.X1080.Cartier
#print axioms Q473.X1080.Cartier.qlin_prod
