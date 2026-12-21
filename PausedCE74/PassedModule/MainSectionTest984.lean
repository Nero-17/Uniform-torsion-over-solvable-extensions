import MainFrameMatching934
import AtlasSectionPointBack
import AtlasSectionFour19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem mainSectionTest984 {K L Ω S J : Type}
    [Field K] [Field L] [Field Ω] [IsAlgClosed Ω] [Field S]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Algebra L S]
    {n c : ℕ} (z : Fin c → L) (E : List (Formula K (Fin n ⊕ Fin c)))
    (w : Formula K (Fin n ⊕ Fin c)) (A : J → Subalgebra L S)
    (i : J) [Algebra.FiniteType L (A i)] (x : Fin n → A i)
    (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter z)))
    (a : ∀ j, A j) (expr : a i = chartExpression x (specializeGraphParameter z w))
    (f : J → S) (hf : ∀ j, f j ≠ 0) :
    (Query.holds id (sectionPointQuery E w) (algebraMap L Ω ∘ z) ∧
      ∀ j, ∃ y : Fin 4 → S,
        Query.holds id (vanishes ((sectionFour19 K c).map (specializeGraphParameter z))) y ∧
        y 0 = (a j : S) ∧ y 1 = (a i : S) ∧ y 2 = f i ∧ y 3 = f j) ↔
    ∃ s : S, s ≠ 0 ∧ (∀ j, (a j : S) = s * f j) ∧ ∀ j, s * f j ∈ A j := by
  constructor
  · rintro ⟨pt,tests⟩
    obtain ⟨v,hv⟩ := sectionPointEval z E w x full rel pt
    have nz : (a i : S) ≠ 0 := by
      intro he
      have hz : a i = 0 := Subtype.ext he
      apply hv
      rw [← expr,hz,map_zero]
    have cross (j) : (a j : S) * f i = (a i : S) * f j := by
      obtain ⟨y,hy,h0,h1,h2,h3⟩ := tests j
      rw [← h0,← h2,← h1,← h3]
      exact (sectionFour19_iff z y).mp hy
    obtain ⟨s,⟨hs,eq,reg,_⟩,_⟩ := frameMatching934 A f hf a i nz cross
    exact ⟨s,hs,eq,reg⟩
  · rintro ⟨s,hs,eq,_⟩
    constructor
    · apply sectionPointBack z E w x full rel (a i) expr
      intro hz
      have hn : (a i : S) ≠ 0 := by rw [eq i]; exact mul_ne_zero hs (hf i)
      exact hn (congrArg (fun t : A i => (t : S)) hz)
    · intro j
      apply sectionFour19_generic
      rw [eq j,eq i,mul_right_comm s]

#print axioms mainSectionTest984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
