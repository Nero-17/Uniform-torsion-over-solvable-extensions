import s04_1080split_2_pair_b

namespace Q473.X1080.Cartier

variable {X G : Type*} [CommGroup G] {W : X → Submonoid G}
  {D E F : X → G}

private theorem transfer_rev (h : QLin W D E) : QLin W E D := by
  obtain ⟨n, hn, f, hf⟩ := h
  refine ⟨n, hn, f⁻¹, fun x => ?_⟩
  have he : (E x / D x) ^ n / f⁻¹ = ((D x / E x) ^ n / f)⁻¹ := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, ← inv_pow]
    ac_rfl
  rw [he, inv_inv]
  exact ⟨(hf x).2, (hf x).1⟩

private theorem transfer_pow (h : QLin W D E) (m : ℕ) : QLin W (D ^ m) (E ^ m) := by
  obtain ⟨n, hn, f, hf⟩ := h
  refine ⟨n, hn, f ^ m, fun x => ?_⟩
  have he : ((D ^ m) x / (E ^ m) x) ^ n / f ^ m = ((D x / E x) ^ n / f) ^ m := by
    simp only [Pi.pow_apply, div_pow, ← pow_mul, Nat.mul_comm m n]
  rw [he, ← inv_pow]
  exact ⟨(W x).pow_mem (hf x).1 m, (W x).pow_mem (hf x).2 m⟩

private theorem transfer_trans (h : QLin W D E) (k : QLin W E F) : QLin W D F := by
  obtain ⟨n, hn, f, hf⟩ := h
  obtain ⟨m, hm, g, hg⟩ := k
  refine ⟨n * m, Nat.mul_pos hn hm, f ^ m * g ^ n, fun x => ?_⟩
  have he : (D x / F x) ^ (n * m) / (f ^ m * g ^ n) =
      ((D x / E x) ^ n / f) ^ m * ((E x / F x) ^ m / g) ^ n := by
    rw [div_pow ((D x / E x) ^ n) f, div_pow ((E x / F x) ^ m) g,
      ← pow_mul, ← pow_mul, Nat.mul_comm m n,
      div_mul_div_comm, ← mul_pow, div_mul_div_cancel]
  rw [he, mul_inv_rev, ← inv_pow, ← inv_pow]
  exact ⟨(W x).mul_mem ((W x).pow_mem (hf x).1 m) ((W x).pow_mem (hg x).1 n),
    (W x).mul_mem ((W x).pow_mem (hg x).2 n) ((W x).pow_mem (hf x).2 m)⟩

theorem big_qlin_transfer {ample : (X → G) → Prop}
    (h : QLin W D E) (hd : Big W ample D) : Big W ample E := by
  obtain ⟨m, hm, A, B, ha, hb, hk⟩ := hd
  exact ⟨m, hm, A, B, ha, hb, transfer_trans (transfer_pow (transfer_rev h) m) hk⟩

end Q473.X1080.Cartier
