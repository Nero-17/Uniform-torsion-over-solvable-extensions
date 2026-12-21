import SearchRootCoordinates
import SearchChart

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query Degree

theorem coefficientProjection91 {K J I R α : Type} [Field K] {d r : ℕ}
    (E : I → Set (MvPolynomial J K)) (tag : I → α)
    (c : R → K) (chart : α → Query R (Fin r ⊕ Fin d))
    (index : Fin r ≃ J × Fin d)
    (encode : ∀ i (x : Fin d → K) (z : coefficientFibre (E i) d x),
      holds c (chart (tag i)) (Sum.elim (fun j => z.val (index j)) x))
    (i : I) (b : Spec (CommRingCat.of K) ⟶ (coefficientFamily (E i) d).B)
    (hb : (coefficientFamily (E i) d).valid b) :
    ∃ x : Fin d → K, Nonempty ((coefficientFamily (E i) d).points b ↪
      {v : Fin r → K // holds c (chart (tag i)) (Sum.elim v x)}) := by
  obtain ⟨x, ⟨q⟩⟩ := coefficient_coordinates (E i) d b hb
  refine ⟨x, ⟨⟨fun y => ⟨fun j => (q y).val (index j), encode i x (q y)⟩, ?_⟩⟩⟩
  intro y z e
  apply q.injective
  apply Subtype.ext
  funext j
  obtain ⟨l, rfl⟩ := index.surjective j
  exact congrFun (congrArg Subtype.val e) l

theorem coefficientRoot91 {K J I R α : Type} [Field K] {d r : ℕ}
    (E : I → Set (MvPolynomial J K)) (tag : I → α)
    (c : R → K) (chart : α → Query R (Fin r ⊕ Fin d))
    (index : Fin r ≃ J × Fin d)
    (encode : ∀ i (x : Fin d → K) (z : coefficientFibre (E i) d x),
      holds c (chart (tag i)) (Sum.elim (fun j => z.val (index j)) x))
    (i : I) (m : ℕ) (actual : (coefficientFamily (E i) d).occurs m) :
    chartOccurs c chart K (tag i) m := by
  obtain ⟨b, hb, ⟨points⟩⟩ := actual
  obtain ⟨x, ⟨q⟩⟩ := coefficientProjection91 E tag c chart index encode i b hb
  exact ⟨x, fun j => (q (points j)).val,
    fun _ _ e => points.injective (q.injective (Subtype.ext e)),
    fun j => (q (points j)).property⟩

#print axioms coefficientProjection91
#print axioms coefficientRoot91
end Q473Plus.Effect.FiniteProof
