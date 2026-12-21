import Q473VolumeTwistTripleCut

namespace Q473Plus.Cad

theorem volume_crossing_pull_cut {S R : Type*} [CommRing S] [CommRing R] [IsDomain R]
    (g : S →+* R) (x x' x'' : S) (v z u y : Sˣ)
    (h : g x ≠ 0) (h' : x' = (v : S) * x) (h'' : x'' = (z : S) * x')
    (a b c : R) (N m j : ℕ)
    (ab : a * g x ^ j = b * g x' ^ j * g (u : S) ^ m)
    (bc : b * g x' ^ j = c * g x'' ^ j * g (y : S) ^ m) :
    let q := Ideal.Quotient.mk (Ideal.span ({g x ^ N} : Set R))
    q a = q c * q (g ((y : S) * (u : S))) ^ m * q (g ((z : S) * (v : S))) ^ j ∧
    (q a = 0 ↔ g x ^ N ∣ c) := by
  intro q
  have eq : q a = q c * q (g ((y : S) * (u : S))) ^ m * q (g ((z : S) * (v : S))) ^ j := by
    apply volume_twist_cancel_before_reduction q h m j
    rw [ab, bc, h'', h']
    simp only [map_mul, mul_pow]
    ring
  refine ⟨eq, ?_⟩
  have hy := ((y * u).isUnit.map g).map q
  have hz := ((z * v).isUnit.map g).map q
  have unit : IsUnit (q (g ((y : S) * (u : S))) ^ m * q (g ((z : S) * (v : S))) ^ j) :=
    (hy.pow m).mul (hz.pow j)
  have zero : q c = 0 ↔ g x ^ N ∣ c := by
    unfold q
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rw [eq, mul_assoc, ← zero]
  obtain ⟨d, hd⟩ := unit
  rw [← hd]
  constructor
  · intro H
    have H' := congrArg (fun f : R ⧸ Ideal.span ({g x ^ N} : Set R) => f * (↑(d⁻¹) : R ⧸ Ideal.span ({g x ^ N} : Set R))) H
    simpa only [mul_assoc, d.mul_inv, mul_one, zero_mul] using H'
  · intro H
    rw [H, zero_mul]

end Q473Plus.Cad

