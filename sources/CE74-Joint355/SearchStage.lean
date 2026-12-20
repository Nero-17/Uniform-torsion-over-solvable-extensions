import SearchProjection
import Q473Plus.Effect.ChildRank

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

def stageFibres (n : ℕ) : List (Option (Option (Fin n))) :=
  List.ofFn (fun i : Fin n => some (some i))

noncomputable def Stage.labels (s : Stage a n) (h : s.Valid) :
    Option (Option (Fin n)) → Ranked K
  | none => a
  | some i => (s.branch h i).val

theorem Stage.finite_rule (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n) :
    (∀ i, Prod.Lex (· < ·) (· < ·) (s.labels h (some i)).rank a.rank) ∧
    ∀ m, a.family.occurs m →
      sampleCheck (fun y => (s.labels h y).family.occurs) m
        (.project (some none) (stageFibres n)) := by
  refine ⟨fun i => (s.branch h i).property,?_⟩
  intro m hm
  refine projection_sample (fun y => (s.labels h y).family) none (some none)
    (stageFibres n) s.V rfl ?_ ?_ m hm
  · intro i hi
    rw [List.getElem?_eq_getElem hi]
    simp only [stageFibres,List.getElem_ofFn,Option.getD_some]
    rfl
  · rw [show (stageFibres n).length = n by simp [stageFibres]]
    exact avoid

#print axioms Stage.finite_rule
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
