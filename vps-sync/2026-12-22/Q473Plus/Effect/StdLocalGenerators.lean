import Mathlib

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
open scoped Pointwise
variable {Ω : Type} [Field Ω] {n : ℕ}

theorem local_eval_ker (z : Fin n → Ω) :
    RingHom.ker (eval z) = Ideal.span (Set.range fun i => X i - C (z i)) := by
  let I := Ideal.span (Set.range fun i => X i - C (z i))
  let π := Ideal.Quotient.mk I
  have eq : π = (π.comp C).comp (eval z) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp only [RingHom.comp_apply, eval_X]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, rfl⟩)
  apply le_antisymm
  · intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π p = 0
    have hz := RingHom.mem_ker.mp hp
    rw [eq, RingHom.comp_apply, hz, map_zero]
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]

theorem local_generators (z : Fin n → Ω) (f : MvPolynomial (Fin n) Ω) :
    Ideal.span (Set.range fun i => (X i - C (z i)) * f) =
      RingHom.ker (eval z) * Ideal.span {f} := by
  rw [local_eval_ker, Ideal.span_mul_span]
  congr 1
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, f, rfl, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at hb
    exact ⟨i, by rw [hb]⟩

theorem local_eval_maximal (z : Fin n → Ω) : (RingHom.ker (eval z)).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro a
  exact ⟨C a, by simp⟩

end Q473Plus.Effect.Atlas.Query

