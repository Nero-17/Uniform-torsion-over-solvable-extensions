import Mathlib

namespace Q473.Upper2316
variable {R S O I J : Type*} [CommRing R] [CommRing S] [CommRing O]
    [Algebra R O] [Fintype I] [Fintype J]

theorem upper (β : Module.Basis J R O) (f : J → J → Matrix I I R)
    (q : R →+* S) (_surj : Function.Surjective q) (l : R) (n _b : ℕ)
    (ker : RingHom.ker q = Ideal.span {l ^ n}) (w : I → O)
    (incl : Set.range (fun u : J × I → S =>
      Matrix.mulVec (Matrix.of fun p r : J × I => q (f p.1 r.1 p.2 r.2)) u) ⊆
      Set.range (fun c : O => fun p : J × I => q (β.repr (c * w p.2) p.1))) :
    ∀ v : J × I → R, ∃ c : O, ∀ a : I,
      algebraMap R O l ^ n ∣ (∑ i, β i * algebraMap R O
        ((Matrix.mulVec (Matrix.of fun p r : J × I => f p.1 r.1 p.2 r.2) v) (i,a))) -
        c * w a := by
  intro v
  obtain ⟨c, hc⟩ := incl ⟨fun p => q (v p), rfl⟩
  refine ⟨c, ?_⟩
  intro a
  let d := fun i : J =>
    (Matrix.mulVec (Matrix.of fun p r : J × I => f p.1 r.1 p.2 r.2) v) (i,a)
  have hd (i : J) : l ^ n ∣ d i - β.repr (c * w a) i := by
    rw [← Ideal.mem_span_singleton, ← ker, RingHom.mem_ker, map_sub, sub_eq_zero]
    simpa [d, Matrix.mulVec, dotProduct] using (congrFun hc (i,a)).symm
  have hsum : algebraMap R O l ^ n ∣
      ∑ i, β i * algebraMap R O (d i - β.repr (c * w a) i) := by
    apply Finset.dvd_sum
    intro i _
    obtain ⟨r, hr⟩ := hd i
    rw [hr, map_mul, map_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hrepr : (∑ i, β i * algebraMap R O (β.repr (c * w a) i)) = c * w a := by
    simpa only [Algebra.smul_def, mul_comm] using β.sum_repr (c * w a)
  simp only [map_sub, mul_sub, Finset.sum_sub_distrib, hrepr] at hsum
  exact hsum

end Q473.Upper2316
