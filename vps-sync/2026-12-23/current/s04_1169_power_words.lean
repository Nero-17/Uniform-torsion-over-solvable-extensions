import Mathlib

open scoped Pointwise
namespace Q473.PowerWords1169

theorem power_words {R ι : Type*} [CommRing R] [Fintype ι]
    (f : ι → R) (n : ℕ) :
    (Ideal.span (Set.range f)) ^ n =
      Ideal.span (Set.range fun w : Fin n → ι => ∏ k, f (w k)) := by
  induction n with
  | zero =>
    have e : (Set.range fun w : Fin 0 → ι => ∏ k, f (w k)) = {1} := by
      ext x
      constructor
      · rintro ⟨w, rfl⟩
        simp
      · intro hx
        refine ⟨Fin.elim0, ?_⟩
        simpa using (Set.mem_singleton_iff.mp hx).symm
    rw [e, pow_zero]
    simp
  | succ n ih =>
    rw [pow_succ', ih, Ideal.span_mul_span]
    apply congrArg (Ideal.span : Set R → Ideal R)
    ext x
    constructor
    · rintro ⟨a, ⟨i, rfl⟩, b, ⟨w, rfl⟩, rfl⟩
      refine ⟨Fin.cons i w, ?_⟩
      simp [Fin.prod_univ_succ]
    · rintro ⟨w, rfl⟩
      refine ⟨f (w 0), ⟨w 0, rfl⟩, _, ⟨fun k : Fin n => w k.succ, rfl⟩, ?_⟩
      exact (Fin.prod_univ_succ (fun k => f (w k))).symm

#print axioms power_words
end Q473.PowerWords1169
