import CommError69

namespace Q473Plus.Lie.Grid.Model
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

theorem comm_log73 (p : R) (a : ℕ) (ha : 2 ≤ a) (u v : Aˣ) (X Y Z : A)
    (hu : ∃ b : A, (u : A) - (1 + p^a • X) = p^(2*a-1) • b)
    (hv : ∃ b : A, (v : A) - (1 + p^a • Y) = p^(2*a-1) • b)
    (hc : ∃ b : A, (↑(u*v*u⁻¹*v⁻¹) : A) - (1 + Z) = p^(4*a-1) • b) :
    ∃ b : A, Z - (p^a • X * (p^a • Y) - p^a • Y * (p^a • X)) = p^(3*a-1) • b := by
  obtain ⟨b, hb⟩ := hu
  obtain ⟨c, hc'⟩ := hv
  obtain ⟨d, hd⟩ := hc
  have norm (t W D : A) (h : t - (1 + p^a • W) = p^(2*a-1) • D) :
      t - 1 = p^a • (W + p^(a-1) • D) := by
    rw [smul_add, smul_smul, ← pow_add, show a+(a-1) = 2*a-1 by omega, ← h]
    abel
  obtain ⟨z, hz⟩ := comm_error69 p a u v _ _ (norm _ _ _ hb) (norm _ _ _ hc')
  have prod (W D V E : A) :
      (W + p^(a-1) • D) * (V + p^(a-1) • E) =
      W * V + p^(a-1) • (W * E + D * (V + p^(a-1) • E)) := by
    rw [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_add, add_assoc]
  rw [prod X b Y c, prod Y c X b, add_sub_add_comm, ← smul_sub, smul_add,
    smul_smul, ← pow_add, show 2*a+(a-1) = 3*a-1 by omega] at hz
  refine ⟨z + ((X*c + b*(Y + p^(a-1) • c)) - (Y*b + c*(X + p^(a-1) • b))) - p^a • d, ?_⟩
  have scale (W V : A) : p^a • W * (p^a • V) = p^(2*a) • (W*V) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, two_mul]
  rw [scale X Y, scale Y X, ← smul_sub, smul_sub (p^(3*a-1)), smul_add (p^(3*a-1)), smul_smul (p^(3*a-1)),
    ← pow_add, show 3*a-1+a = 4*a-1 by omega, ← hd, ← hz]
  abel

end Q473Plus.Lie.Grid.Model

