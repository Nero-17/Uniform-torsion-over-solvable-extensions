import Q473VolumeCrossingPullCut

namespace Q473Plus.Cad

theorem volume_crossing_section_cut {S R : Type*} [CommRing S] [CommRing R] [IsDomain R]
    (g : S →+* R) (x x' x'' : S) (v z u y : Sˣ)
    (h : g x ≠ 0) (h' : x' = (v : S) * x) (h'' : x'' = (z : S) * x')
    (L L' L'' a b c sectionValue : R) (N m j : ℕ)
    (hL : L ≠ 0) (hL' : L' = g (u : S) * L) (hL'' : L'' = g (y : S) * L')
    (ha : sectionValue = a * g x ^ j * L ^ m)
    (hb : sectionValue = b * g x' ^ j * L' ^ m)
    (hc : sectionValue = c * g x'' ^ j * L'' ^ m) :
    let q := Ideal.Quotient.mk (Ideal.span ({g x ^ N} : Set R))
    let q'' := Ideal.Quotient.mk (Ideal.span ({g x'' ^ N} : Set R))
    q a = q c * q (g ((y : S) * (u : S))) ^ m * q (g ((z : S) * (v : S))) ^ j ∧
      (q a = 0 ↔ q'' c = 0) := by
  intro q q''
  have hn : L' ≠ 0 := by
    rw [hL']
    exact mul_ne_zero (u.isUnit.map g).ne_zero hL
  have ab := ha.symm.trans hb
  have bc := hb.symm.trans hc
  rw [hL', mul_pow, ← mul_assoc] at ab
  rw [hL'', mul_pow, ← mul_assoc] at bc
  obtain ⟨eq, vanish⟩ := volume_crossing_pull_cut g x x' x'' v z u y h h' h'' a b c N m j
    (mul_right_cancel₀ (pow_ne_zero m hL) ab) (mul_right_cancel₀ (pow_ne_zero m hn) bc)
  refine ⟨eq, vanish.trans ?_⟩
  unfold q''
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have he : g x'' ^ N = g ((z : S) * (v : S)) ^ N * g x ^ N := by
    rw [h'', h', ← mul_assoc, map_mul, mul_pow]
  rw [he]
  have hu : IsUnit (g ((z : S) * (v : S)) ^ N) := ((z * v).isUnit.map g).pow N
  obtain ⟨d, hd⟩ := hu
  rw [← hd]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨(↑(d⁻¹) : R) * r, ?_⟩
    rw [← mul_assoc, mul_comm (d : R) (g x ^ N), mul_assoc (g x ^ N) (d : R), d.mul_inv, mul_one]
  · rintro ⟨r, rfl⟩
    exact ⟨(d : R) * r, by rw [mul_comm (d : R) (g x ^ N), mul_assoc]⟩

end Q473Plus.Cad
