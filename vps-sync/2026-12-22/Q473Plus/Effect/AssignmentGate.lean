import Q473Plus.Effect.PatchRelations
import Q473Plus.Effect.HeightRecipe
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K R L : Type} [Field K] [CommRing R] [Algebra K R] [CommRing L] [Algebra K L] {n : ℕ}

theorem ring_expression_map (v : R →ₐ[K] L) (x : Fin n → R) (p : Formula K (Fin n)) :
    v (chartExpression x p) = chartExpression (fun i => v (x i)) p := by
  induction p <;> simp_all [chartExpression]

theorem algebra_assignment (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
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
    rw [← show (fun i => v (x i)) = y from funext hv,← ring_expression_map v x,hz,map_zero]


variable {m : ℕ}
def assignmentGate [DecidableEq L] (eqs : List (Formula K (Fin n)))
    (r : Fin m → L) (G : Fin n → Formula K (Fin m)) : Bool :=
  eqs.all fun p => decide (chartExpression (fun i => chartExpression r (G i)) p = 0)

theorem assignmentGate_iff [DecidableEq L] (x : Fin n → R)
    (full : Algebra.adjoin K (Set.range x) = ⊤)
    (eqs : List (Formula K (Fin n))) (rel : relations x eqs)
    (r : Fin m → L) (G : Fin n → Formula K (Fin m)) :
    assignmentGate eqs r G = true ↔ ∃! σ : R →ₐ[K] L, ∀ i, σ (x i) = chartExpression r (G i) := by
  simp only [assignmentGate,List.all_eq_true,decide_eq_true_eq]
  rw [algebra_assignment x full eqs rel]
  constructor
  · rintro ⟨σ,hσ⟩
    refine ⟨σ,hσ,?_⟩
    intro τ hτ
    have same : τ.comp (aeval x) = σ.comp (aeval x) := by
      ext i
      simp [hτ,hσ]
    have onto : Function.Surjective (aeval (R := K) x) := by
      rwa [← AlgHom.range_eq_top,← Algebra.adjoin_range_eq_range_aeval]
    apply AlgHom.ext
    intro a
    obtain ⟨p,rfl⟩ := onto a
    exact DFunLike.congr_fun same p
  · exact ExistsUnique.exists

theorem assignmentGate_complete [Encodable K] [DecidableEq L] (x : Fin n → R)
    (full : Algebra.adjoin K (Set.range x) = ⊤)
    (eqs : List (Formula K (Fin n))) (rel : relations x eqs)
    (r : Fin m → L) (span : Algebra.adjoin K (Set.range r) = ⊤)
    (σ : R →ₐ[K] L) :
    ∃ code : ℕ, let G := (Encodable.decode (α := Fin n → Formula K (Fin m)) code).getD (fun _ => .coeff 0)
                assignmentGate eqs r G = true ∧ ∀ i, σ (x i) = chartExpression r (G i) := by
  let G := fun i => (localFormula r span (σ (x i))).val
  have h : ∀ i, σ (x i) = chartExpression r (G i) :=
    fun i => (localFormula r span (σ (x i))).property.symm
  refine ⟨Encodable.encode G,?_⟩
  simp only [Encodable.encodek,Option.getD_some]
  refine ⟨?_,h⟩
  simp only [assignmentGate,List.all_eq_true,decide_eq_true_eq]
  exact (algebra_assignment x full eqs rel _).mpr ⟨σ,h⟩

end Q473Plus.Effect.Payload
