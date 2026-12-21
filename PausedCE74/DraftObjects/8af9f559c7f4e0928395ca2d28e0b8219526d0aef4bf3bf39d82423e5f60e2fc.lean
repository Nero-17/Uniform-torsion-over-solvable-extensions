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
    rw [ab, bc, h'', h', map_mul, map_mul, map_mul, map_mul]
    ring
  refine ⟨eq, ?_⟩
  have hy := ((y * u).isUnit.map g).map q
  have hz := ((z * v).isUnit.map g).map q
  have unit : IsUnit (q (g ((y : S) * (u : S))) ^ m * q (g ((z : S) * (v : S))) ^ j) :=
    (hy.pow m).mul (hz.pow j)
  rw [eq, mul_assoc, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨fun H => unit.mul_left_inj.mp (H.trans (zero_mul _).symm), fun H => by rw [H, zero_mul]⟩

end Q473Plus.Cad
