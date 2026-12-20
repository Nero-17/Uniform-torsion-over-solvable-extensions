import Q473Plus.Effect.LocalPresentation
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K R L : Type} [Field K] [CommRing R] [Algebra K R] [Field L] [Algebra K L] {n : ℕ}

theorem expression_aeval (x : Fin n → R) (p : Formula K (Fin n)) :
    aeval x (p.poly id) = chartExpression x p := by
  induction p <;> simp_all [Formula.poly,chartExpression]

def relations (x : Fin n → R) (eqs : List (Formula K (Fin n))) : Prop :=
  RingHom.ker (aeval (R := K) x).toRingHom =
    Ideal.span ((fun p : Formula K (Fin n) => p.poly id) '' {p | p ∈ eqs})

theorem patch_points (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (eqs : List (Formula K (Fin n))) (rel : relations x eqs) (y : Fin n → L) :
    (∀ p ∈ eqs, chartExpression y p = 0) ↔ ∃ v : R →ₐ[K] L, ∀ i, v (x i) = y i := by
  let f := (aeval (R := K) x).toRingHom
  let g := (aeval (R := K) y).toRingHom
  have onto : Function.Surjective f := by
    rw [Algebra.adjoin_range_eq_range_aeval] at full
    intro r
    have h : r ∈ (aeval (R := K) x).range := by rw [full];trivial
    exact h
  constructor
  · intro vanish
    have ker : RingHom.ker f ≤ RingHom.ker g := by
      rw [show RingHom.ker f = _ from rel]
      apply Ideal.span_le.mpr
      rintro _ ⟨p,hp,rfl⟩
      exact RingHom.mem_ker.mpr ((expression_aeval y p).trans (vanish p hp))
    let v := f.liftOfSurjective onto ⟨g,ker⟩
    have e (p : MvPolynomial (Fin n) K) : v (aeval x p) = aeval y p :=
      f.liftOfSurjective_comp_apply onto ⟨g,ker⟩ p
    refine ⟨⟨v,fun a => ?_⟩,fun i => ?_⟩
    · simpa using e (C a)
    · simpa using e (X i)
  · rintro ⟨v,hv⟩ p hp
    have mem : p.poly id ∈ RingHom.ker f := by
      rw [show RingHom.ker f = _ from rel]
      exact Ideal.subset_span ⟨p,hp,rfl⟩
    have hz : chartExpression x p = 0 :=
      (expression_aeval x p).symm.trans (RingHom.mem_ker.mp mem)
    rw [← show (fun i => v (x i)) = y from funext hv,← expression_map v x,hz,map_zero]
end Q473Plus.Effect.Payload
