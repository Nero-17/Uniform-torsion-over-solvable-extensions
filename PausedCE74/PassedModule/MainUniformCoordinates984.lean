import HilbertFormulaPresentation
import MainSectionTest984
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
set_option maxHeartbeats 4000000

theorem mainUniformCoordinates984 {K L S J : Type} [Field K] [Field L] [Field S]
    [Algebra K L] [Algebra L S] [Fintype J] {c : ℕ} (z : Fin c → L)
    (A : J → Subalgebra L S) [∀ j, Algebra.FiniteType L (A j)]
    (a : ∀ j, A j) :
    ∃ (n : ℕ) (x : ∀ j, Fin (n+1) → A j) (E : J → List (Formula L (Fin (n+1)))),
      (∀ j, Algebra.adjoin L (Set.range (x j)) = ⊤) ∧
      (∀ j, relations (x j) (E j)) ∧
      (∀ j, x j 0 = a j) ∧
      (∀ j, chartExpression (x j) (specializeGraphParameter z
        (.var (.inl 0) : Formula K (Fin (n+1) ⊕ Fin c))) = a j) ∧
      ∀ j, chartExpression (fun k => (A j).val (x j k)) (specializeGraphParameter z
        (.var (.inl 0) : Formula K (Fin (n+1) ⊕ Fin c))) = (a j : S) := by
  classical
  choose m y P hy using fun j => hilbert_formula_presentation L (A j)
  let n := Finset.univ.sup m
  have bound (j : J) : m j ≤ n := Finset.le_sup (f := m) (Finset.mem_univ j)
  let tail : ∀ j, Fin n → A j := fun j k =>
    if h : k.val < m j then y j ⟨k.val,h⟩ else 0
  let x : ∀ j, Fin (n+1) → A j := fun j => Fin.cons (a j) (tail j)
  have first (j) : x j 0 = a j := by simp [x]
  have full (j) : Algebra.adjoin L (Set.range (x j)) = ⊤ := by
    apply top_unique
    rw [← (hy j).1]
    apply Algebra.adjoin_mono
    rintro _ ⟨k,rfl⟩
    refine ⟨(Fin.castLE (bound j) k).succ,?_⟩
    simp [x,tail,k.isLt]
  choose E rel using fun j => Payload.finite_relations (K := L) (x j)
  refine ⟨n,x,E,full,rel,first,?_,?_⟩
  · intro j
    exact first j
  · intro j
    exact congrArg (A j).val (first j)

#print axioms mainUniformCoordinates984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
