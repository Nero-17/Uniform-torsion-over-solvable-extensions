import Q473Plus.Effect.MemberQuery
import Q473Plus.Effect.ChartDegree
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R Ω : Type} [Field Ω] {n m : ℕ}

/-- Field case of Hermann's theorem, Aschenbrenner, JAMS 2004, introduction p.1. -/
def HermannBound (Ω : Type) [Field Ω] : Prop :=
  ∀ {n m : ℕ} (d : ℕ), 0 < d → ∀ (g : Fin m → MvPolynomial (Fin n) Ω)
    (p : MvPolynomial (Fin n) Ω), (∀ j, (g j).totalDegree ≤ d) → p.totalDegree ≤ d →
    p ∈ Ideal.span (Set.range g) → ∃ u : Fin m → MvPolynomial (Fin n) Ω,
      (∀ j, (u j).totalDegree ≤ (2*d)^(2^n)) ∧ ∑ j, u j * g j = p

def degreeCap (g : Fin m → Formula R (Fin n)) (p : Formula R (Fin n)) :=
  max 1 (max p.bound (Finset.univ.sup fun i => (g i).bound))

def idealMember (one : R) (g : Fin m → Formula R (Fin n)) (p : Formula R (Fin n)) :=
  memberQuery one ((2*degreeCap g p)^(2^n)) g p

theorem idealMember_spec [Infinite Ω] (ref : HermannBound Ω) (c : R → Ω) (one : R)
    (hc : c one = 1) (g : Fin m → Formula R (Fin n)) (p : Formula R (Fin n)) :
    holds c (idealMember one g p) (Empty.elim : Empty → Ω) ↔
      p.poly c ∈ Ideal.span (Set.range fun i => (g i).poly c) := by
  rw [idealMember,memberQuery_spec c one hc]
  constructor
  · rintro ⟨u,h⟩
    exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨_,h⟩
  · intro hp
    have hg (j : Fin m) : ((g j).poly c).totalDegree ≤ degreeCap g p :=
      (Formula.degree_bound c _).trans ((Finset.le_sup (f := fun i => (g i).bound)
        (Finset.mem_univ j)).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hd : (p.poly c).totalDegree ≤ degreeCap g p :=
      (Formula.degree_bound c _).trans ((le_max_left _ _).trans (le_max_right _ _))
    obtain ⟨u,hu,eq⟩ := ref (degreeCap g p) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
      (fun i => (g i).poly c) _ hg hd hp
    choose a ha using fun j => multiplier_complete (u j) (hu j)
    exact ⟨a,by simp only [ha];exact eq⟩
end Q473Plus.Effect.Atlas.Query
