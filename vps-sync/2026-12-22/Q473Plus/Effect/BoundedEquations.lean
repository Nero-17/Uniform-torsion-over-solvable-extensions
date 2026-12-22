import Q473Plus.Effect.PolynomialUnit
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
noncomputable section
variable {k Ω J : Type} [Field k] [Field Ω] [Algebra k Ω] {a b n d e : ℕ}

private theorem outside {p : MvPolynomial J Ω} {s : J →₀ ℕ}
    (hp : p.totalDegree ≤ d) (hs : ¬ s.degree ≤ d) : p.coeff s = 0 := by
  by_contra h
  exact hs ((le_totalDegree (mem_support_iff.mpr h)).trans hp)

private theorem bounded_synthesis
    (D : Fin a ≃ {s : J →₀ ℕ // s.degree ≤ d}) (v : Fin a → Ω) :
    ∃ p : MvPolynomial J Ω, p.totalDegree ≤ d ∧ ∀ i, p.coeff (D i).val = v i := by
  classical
  refine ⟨∑ i, monomial (D i).val (v i),?_,?_⟩
  · apply Finset.sup_le
    intro s hs
    by_contra h
    apply mem_support_iff.mp hs
    rw [coeff_sum]
    exact Finset.sum_eq_zero fun i _ => by
      have ne : (D i).val ≠ s := fun e => h (e ▸ (D i).property)
      simp [coeff_monomial,ne]
  · intro i
    rw [coeff_sum,Finset.sum_eq_single i]
    · simp
    · intro j _ h
      have ne : (D j).val ≠ (D i).val := fun e => h (D.injective (Subtype.ext e))
      simp [coeff_monomial,ne]
    · simp

def boundedVariable {k : Type} [CommRing k] {I : Type} (D : Fin a ≃ {s : J →₀ ℕ // s.degree ≤ d})
    (j : Fin a → I) (s : J →₀ ℕ) : MvPolynomial I k :=
  if h : s.degree ≤ d then X (j (D.symm ⟨s,h⟩)) else 0

theorem boundedVariable_eval {I : Type} (D : Fin a ≃ {s : J →₀ ℕ // s.degree ≤ d})
    (j : Fin a → I) (x : I → Ω) (p : MvPolynomial J Ω) (hp : p.totalDegree ≤ d)
    (h : ∀ i, p.coeff (D i).val = x (j i)) (s : J →₀ ℕ) :
    aeval x (boundedVariable (k := k) D j s) = p.coeff s := by
  unfold boundedVariable
  split
  next hs =>
    rw [aeval_X,← h]
    simp
  next hs => rw [map_zero,outside hp hs]

variable [DecidableEq J]
def boundedEquations {k : Type} [CommRing k] (D : Fin a ≃ {s : J →₀ ℕ // s.degree ≤ d})
    (E : Fin b ≃ {s : J →₀ ℕ // s.degree ≤ e})
    (T : Fin n ≃ {s : J →₀ ℕ // s.degree ≤ d+e})
    (F : MvPolynomial J k) (i : Fin n) : MvPolynomial (Fin a ⊕ Fin b) k :=
  (∑ s ∈ Finset.HasAntidiagonal.antidiagonal (T i).val,
    boundedVariable D Sum.inl s.1 * boundedVariable E Sum.inr s.2) - C (F.coeff (T i).val)

theorem boundedEquations_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (D : Fin a ≃ {s : J →₀ ℕ // s.degree ≤ d})
    (E : Fin b ≃ {s : J →₀ ℕ // s.degree ≤ e})
    (T : Fin n ≃ {s : J →₀ ℕ // s.degree ≤ d+e})
    (F : MvPolynomial J A) (i : Fin n) :
    MvPolynomial.map φ (boundedEquations D E T F i) =
      boundedEquations D E T (MvPolynomial.map φ F) i := by
  simp only [boundedEquations,map_sub,map_sum,map_mul,map_C,coeff_map]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x.1.degree ≤ d <;> by_cases g : x.2.degree ≤ e <;>
    simp [boundedVariable,h,g]

theorem boundedEquations_iff (D : Fin a ≃ {s : J →₀ ℕ // s.degree ≤ d})
    (E : Fin b ≃ {s : J →₀ ℕ // s.degree ≤ e})
    (T : Fin n ≃ {s : J →₀ ℕ // s.degree ≤ d+e})
    (F : MvPolynomial J k) (hF : F.totalDegree = d+e) :
    (∃ x : Fin a ⊕ Fin b → Ω, ∀ i, aeval x (boundedEquations D E T F i) = 0) ↔
    ∃ p q : MvPolynomial J Ω, p.totalDegree = d ∧ q.totalDegree = e ∧
      p * q = MvPolynomial.map (algebraMap k Ω) F := by
  have test (x : Fin a ⊕ Fin b → Ω) (p q : MvPolynomial J Ω)
      (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ e)
      (u : ∀ i, p.coeff (D i).val = x (Sum.inl i))
      (v : ∀ i, q.coeff (E i).val = x (Sum.inr i)) (i : Fin n) :
      aeval x (boundedEquations D E T F i) = 0 ↔
      (p*q).coeff (T i).val = (MvPolynomial.map (algebraMap k Ω) F).coeff (T i).val := by
    simp only [boundedEquations,map_sub,map_sum,map_mul,aeval_C,
      boundedVariable_eval (k := k) D Sum.inl x p hp u,
      boundedVariable_eval (k := k) E Sum.inr x q hq v,sub_eq_zero,coeff_mul,coeff_map]
  have hmap : (MvPolynomial.map (algebraMap k Ω) F).totalDegree = d+e := by
    have he : (MvPolynomial.map (algebraMap k Ω) F).support = F.support := by
      ext s
      simp only [mem_support_iff,coeff_map,map_ne_zero_iff _ (algebraMap k Ω).injective]
    unfold totalDegree
    rw [he]
    exact hF
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨p,hp,u⟩ := bounded_synthesis D (fun i => x (Sum.inl i))
    obtain ⟨q,hq,v⟩ := bounded_synthesis E (fun i => x (Sum.inr i))
    have eq : p * q = MvPolynomial.map (algebraMap k Ω) F := by
      ext s
      by_cases hs : s.degree ≤ d+e
      · obtain ⟨i,hi⟩ := T.surjective ⟨s,hs⟩
        have he : (T i).val = s := congrArg Subtype.val hi
        rw [← he]
        exact (test x p q hp hq u v i).mp (hx i)
      · rw [outside ((totalDegree_mul p q).trans (Nat.add_le_add hp hq)) hs,
            outside hmap.le hs]
    have bd := totalDegree_mul p q
    rw [eq,hmap] at bd
    exact ⟨p,q,by omega,by omega,eq⟩
  · rintro ⟨p,q,hp,hq,h⟩
    let x := Sum.elim (fun i => p.coeff (D i).val) (fun i => q.coeff (E i).val)
    exact ⟨x,fun i => (test x p q hp.le hq.le (fun _ => rfl) (fun _ => rfl) i).mpr (by rw [h])⟩
theorem bounded_code_iff (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [DecidableEq (MvPolynomial (Fin a ⊕ Fin b) k)]
    (D : Fin a ≃ {s : J →₀ ℕ // s.degree ≤ d})
    (E : Fin b ≃ {s : J →₀ ℕ // s.degree ≤ e})
    (T : Fin n ≃ {s : J →₀ ℕ // s.degree ≤ d+e})
    (F : MvPolynomial J k) (hF : F.totalDegree = d+e)
    (enum : ℕ → MvPolynomial (Fin a ⊕ Fin b) k) (onto : Function.Surjective enum) :
    (∃ s, unitCode enum (boundedEquations D E T F) s = true) ↔
    ¬ ∃ p q : MvPolynomial J Ω, p.totalDegree = d ∧ q.totalDegree = e ∧
      p * q = MvPolynomial.map (algebraMap k Ω) F := by
  rw [polynomial_unit_code Ω enum onto, boundedEquations_iff D E T F hF]
end
end Q473Plus.Effect.Atlas.Query
