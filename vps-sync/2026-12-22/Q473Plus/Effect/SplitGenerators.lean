import Q473Plus.Effect.PresentedAssignment
import Q473Plus.Effect.NonemptyTest
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    {n : ℕ} (x : Fin n → R) (y : Fin n → S)
    (E F : List (Formula K (Fin n)))

theorem split_generators
    (full : Algebra.adjoin K (Set.range x) = ⊤) (rel : relations x E)
    (span : Algebra.adjoin K (Set.range y) = ⊤) (pres : relations y F)
    (p : S →ₐ[K] R) (px : ∀ i, p (y i) = x i) :
    (∃ σ : R →ₐ[K] S, p.comp σ = AlgHom.id K R) ↔
    ∃ G : Fin n → Formula K (Fin n),
      (∀ q ∈ E, (q.substitute G).poly id ∈ equationIdeal F) ∧
      (∀ i, (Formula.sub (G i) (.var i)).poly id ∈ equationIdeal E) := by
  have zero {A : Type} [CommRing A] [Algebra K A] (v : Fin n → A) (B : List (Formula K (Fin n)))
      (h : relations v B) (q : Formula K (Fin n)) :
      q.poly id ∈ equationIdeal B ↔ chartExpression v q = 0 := by
    change q.poly id ∈ Ideal.span _ ↔ _
    rw [← h,RingHom.mem_ker]
    exact eq_iff_eq_cancel_right.mpr (expression_aeval v q)
  have hx (G : Fin n → Formula K (Fin n)) (i : Fin n) :
      (Formula.sub (G i) (.var i)).poly id ∈ equationIdeal E ↔
        p (chartExpression y (G i)) = x i := by
    rw [zero x E rel,ring_expression_map,show (fun i => p (y i)) = x from funext px]
    simp [chartExpression,sub_eq_zero]
  constructor
  · rintro ⟨σ,hσ⟩
    classical
    choose G hg using fun i => (show ∃ q : Formula K (Fin n), chartExpression y q = σ (x i) from
      by
        rw [Algebra.adjoin_range_eq_range_aeval] at span
        have mem : σ (x i) ∈ (aeval (R := K) y).range := by rw [span]; trivial
        obtain ⟨q,hq⟩ := mem
        obtain ⟨u,hu⟩ := formula_surj q
        exact ⟨u,by rw [← expression_aeval,hu]; exact hq⟩)
    refine ⟨G,?_,fun i => (hx G i).mpr ?_⟩
    · intro q hq
      rw [zero y F pres,assignment_subst]
      exact (algebra_assignment x full E rel _).mpr ⟨σ,fun i => (hg i).symm⟩ q hq
    · rw [hg]
      exact DFunLike.congr_fun hσ (x i)
  · rintro ⟨G,hg,hp⟩
    obtain ⟨σ,hσ⟩ := (algebra_assignment x full E rel (fun i => chartExpression y (G i))).mp
      (fun q hq => (assignment_subst y G q).symm.trans ((zero y F pres _).mp (hg q hq)))
    refine ⟨σ,?_⟩
    apply AlgHom.ext_of_adjoin_eq_top full
    rintro _ ⟨i,rfl⟩
    rw [AlgHom.comp_apply,hσ]
    exact (hx G i).mp (hp i)

end Q473Plus.Effect.Payload
