import Mathlib

namespace Q473.Lower2316
variable {R S O I J : Type*} [CommRing R] [CommRing S] [CommRing O]
    [Algebra R O] [Fintype I] [Fintype J]

theorem lower (β : Module.Basis J R O) (f : J → J → Matrix I I R)
    (q : R →+* S) (surj : Function.Surjective q) (l : R) (n b : ℕ)
    (ker : RingHom.ker q = Ideal.span {l ^ n}) (w : I → O)
    (incl : ∀ v ∈ Set.range (fun c : O => fun p : J × I =>
      q (β.repr (c * w p.2) p.1)), ∃ u : J × I → S,
      Matrix.mulVec (Matrix.of fun p r : J × I => q (f p.1 r.1 p.2 r.2)) u =
        q l ^ b • v) :
    ∀ c : O, ∃ z : J → I → O, ∀ k,
      algebraMap R O l ^ n ∣ algebraMap R O l ^ b * (c * w k) -
        ∑ j, ∑ t, (∑ i, β i * algebraMap R O (f i j k t)) * z j t := by
  intro c
  obtain ⟨u, hu⟩ := incl _ ⟨c, rfl⟩
  choose x hx using fun p => surj (u p)
  refine ⟨fun j t => algebraMap R O (x (j,t)), ?_⟩
  intro k
  let a := fun i => l ^ b * β.repr (c * w k) i
  let d := fun i => ∑ j, ∑ t, f i j k t * x (j,t)
  have hd (i : J) : l ^ n ∣ a i - d i := by
    rw [← Ideal.mem_span_singleton, ← ker, RingHom.mem_ker, map_sub, sub_eq_zero]
    have e := congrFun hu (i,k)
    simpa [a, d, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hx, smul_eq_mul] using e.symm
  have hsum : algebraMap R O l ^ n ∣
      ∑ i, β i * algebraMap R O (a i - d i) := by
    apply Finset.dvd_sum
    intro i _
    obtain ⟨r, hr⟩ := hd i
    rw [hr, map_mul, map_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have ha : (∑ i, β i * algebraMap R O (a i)) =
      algebraMap R O l ^ b * (c * w k) := by
    calc
      _ = algebraMap R O l ^ b * ∑ i, β.repr (c * w k) i • β i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [a, map_mul, map_pow, Algebra.smul_def]
        ring
      _ = _ := by rw [β.sum_repr]
  simp only [map_sub, mul_sub, Finset.sum_sub_distrib, ha] at hsum
  have he : (∑ i, β i * algebraMap R O (d i)) =
      ∑ j, ∑ t, (∑ i, β i * algebraMap R O (f i j k t)) *
        algebraMap R O (x (j,t)) := by
    simp only [d, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [he] at hsum
  exact hsum

#print axioms lower
end Q473.Lower2316
