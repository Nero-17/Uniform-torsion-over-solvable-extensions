import Mathlib

namespace Q473.CE74.RayTransport2417
variable {r : ℕ} {G : Type*} [Group G]

abbrev Ray (r : ℕ) :=
  {v : Fin r → ℕ // v ≠ 0 ∧ ∀ a : ℕ, (∀ i, a ∣ v i) → a = 1}

/-- The local winding representation is based at a fixed reference
point of the stratum. The chosen path identifies its fibre with the
global reference fibre by p. -/
def operatorAt (T : Multiplicative (Fin r → ℤ) →* G) (p : G) (v : Ray r) : G :=
  MulAut.conj p (T (Multiplicative.ofAdd (fun i => (v.val i : ℤ))))

theorem change_path (T : Multiplicative (Fin r → ℤ) →* G)
    (p q : G) (v : Ray r) :
    operatorAt T q v = MulAut.conj (q * p⁻¹) (operatorAt T p v) ∧
    (IsOfFinOrder (operatorAt T q v) ↔ IsOfFinOrder (operatorAt T p v)) := by
  have h : operatorAt T q v = MulAut.conj (q * p⁻¹) (operatorAt T p v) := by
    simp only [operatorAt, MulAut.conj_apply]
    group
  refine ⟨h, ?_⟩
  rw [h, isOfFinOrder_iff_pow_eq_one, isOfFinOrder_iff_pow_eq_one]
  constructor
  · rintro ⟨n, hn, he⟩
    refine ⟨n, hn, (MulAut.conj (q * p⁻¹)).injective ?_⟩
    rw [map_pow, he, map_one]
  · rintro ⟨n, hn, he⟩
    exact ⟨n, hn, by rw [← map_pow, he, map_one]⟩

end Q473.CE74.RayTransport2417
