import Q473VolumeTwistTripleCut
namespace Q473Plus.Cad

theorem volume_triple_unit_pow {R : Type*} [CommRing R] (u : Rˣ) (n : ℕ) :
    (↑(u ^ n) : R) = (u : R) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change (↑(u ^ n) : R) * (u : R) = _
    rw [ih]

theorem volume_reduced_triple_cut {R : Type*} [CommRing R] [IsDomain R]
    (w w' w'' a b c : R) (hw : w ≠ 0) (e N m j : ℕ) (u v y z : Rˣ)
    (h1 : w' = (v : R) * w) (h2 : w'' = (z : R) * w')
    (ab : a * (w ^ e) ^ j = b * (w' ^ e) ^ j * (u : R) ^ m)
    (bc : b * (w' ^ e) ^ j = c * (w'' ^ e) ^ j * (y : R) ^ m) :
    let q := Ideal.Quotient.mk (Ideal.span ({w ^ (e * N)} : Set R))
    q a = q c * q ((y : R) * (u : R)) ^ m * q ((z : R) * (v : R)) ^ (e * j) := by
  have h1e : w' ^ e = ((v ^ e : Rˣ) : R) * w ^ e := by
    rw [h1, mul_pow, volume_triple_unit_pow]
  have h2e : w'' ^ e = ((z ^ e : Rˣ) : R) * w' ^ e := by
    rw [h2, mul_pow, volume_triple_unit_pow]
  rw [h1e] at ab
  rw [h2e, h1e] at bc
  have h := volume_twist_triple_cut w a b c hw e N m j u (v ^ e) y (z ^ e) ab bc
  intro q
  rw [pow_mul (q ((z : R) * (v : R))) e j, ← map_pow q ((z : R) * (v : R)) e, mul_pow (z : R) (v : R)]
  simpa only [volume_triple_unit_pow] using h

end Q473Plus.Cad


