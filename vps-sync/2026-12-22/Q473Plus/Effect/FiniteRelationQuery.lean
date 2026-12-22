import Q473Plus.Effect.IdealEqualityQuery
import Q473Plus.Effect.MatrixSubstitution
import Q473Plus.Effect.QuotientSpanCertificate
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R Ω : Type} [Field Ω] {n d m : ℕ}

def widen (d : ℕ) (q : Formula R (Fin n)) : Formula (R ⊕ Fin d) (Fin n) :=
  q.recode (fun r => .coeff (.inl r)) Formula.var

theorem widen_spec (c : R → Ω) (u : Fin d → Ω) (q : Formula R (Fin n)) :
    (widen d q).poly (familyCoeff c u) = q.poly c := by
  unfold widen
  induction q <;> simp_all [Formula.recode,Formula.poly,familyCoeff]

def linearRelation (one : R) (g : Fin m → Formula R (Fin n))
    (s : Fin d → Formula R (Fin n)) (q : Formula R (Fin n)) : Query R Empty :=
  .some d (rename Sum.inl (realize (idealMember (.inl one) (fun j => widen d (g j))
    (.sub (widen d q) (matrixSum (.inl one) fun j : Fin d =>
      .mul (.coeff (.inr j)) (widen d (s j))))) Empty.elim))

theorem linearRelation_spec [Infinite Ω] (ref : HermannBound Ω) (c : R → Ω) (one : R)
    (hc : c one = 1) (g : Fin m → Formula R (Fin n)) (s : Fin d → Formula R (Fin n))
    (q : Formula R (Fin n)) :
    holds c (linearRelation one g s q) (Empty.elim : Empty → Ω) ↔
      ∃ u : Fin d → Ω, q.poly c - ∑ j, u j • (s j).poly c ∈
        Ideal.span (Set.range fun j => (g j).poly c) := by
  rw [linearRelation,holds]
  apply exists_congr
  intro u
  rw [holds_rename,realize_spec]
  change holds (familyCoeff c u) _ (u ∘ Empty.elim) ↔ _
  rw [show u ∘ (Empty.elim : Empty → Fin d) = Empty.elim from funext fun i => i.elim,
    idealMember_spec ref _ _ (by simp [familyCoeff,hc])]
  simp only [Formula.poly,matrixSum_poly,widen_spec]
  simp [familyCoeff,Algebra.smul_def]

def finiteRelations (one : R) (g : Fin m → Formula R (Fin n))
    (s : Fin d → Formula R (Fin n)) : Query R Empty :=
  .both (linearRelation one g s (.coeff one))
    (eachQuery one fun i : Fin n => eachQuery one fun j : Fin d =>
      linearRelation one g s (.mul (s j) (.var i)))

theorem finiteRelations_span [Infinite Ω] (ref : HermannBound Ω) (c : R → Ω) (one : R)
    (hc : c one = 1) (g : Fin m → Formula R (Fin n)) (s : Fin d → Formula R (Fin n))
    (h : holds c (finiteRelations one g s) (Empty.elim : Empty → Ω)) :
    let I := Ideal.span (Set.range fun j => (g j).poly c)
    ∃ S : Finset (MvPolynomial (Fin n) Ω ⧸ I),
      Submodule.span Ω (S : Set (MvPolynomial (Fin n) Ω ⧸ I)) = ⊤ ∧ S.card ≤ d := by
  simp only [finiteRelations,holds,eachQuery_spec,linearRelation_spec ref c one hc,
    Formula.poly,hc,map_one] at h
  obtain ⟨⟨a,ha⟩,hb⟩ := h
  choose b hstep using hb
  exact Payload.GeometricFamily.Ranked.quotient_span_certificate _ (fun j => (s j).poly c)
    a b ha hstep
end Q473Plus.Effect.Atlas.Query
