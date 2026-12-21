import SearchRootOccurs
import SamplesPolarCutPoint295
import SearchRootEquations
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.FiniteProof.Extend19
set_option maxHeartbeats 4000000
theorem polarCutDistinctExt302 {K J : Type} [Field K] [Finite J]
    (E : List (MvPolynomial J K)) (d : ℕ)
    (b : Spec (CommRingCat.of K) ⟶ (cutFamily {p | p ∈ E} d).B)
    (hb : (cutFamily {p | p ∈ E} d).valid b) :
    ∃ (a : Fin d → K)
      (e : (cutFamily {p | p ∈ E} d).points b ↪ coefficientFibre {p | p ∈ E} d a),
      ∀ (L : Type) [Field L] (g : K →+* L) (s : Finset ((cutFamily {p | p ∈ E} d).points b)),
        ∃ t : Finset (J × Fin d → L), t.card = s.card ∧
        ∀ y ∈ t, satisfies ((rootEquations E d).map (MvPolynomial.map g))
          [MvPolynomial.map g (separableOpen K J d)] (Sum.elim (g ∘ a) y) := by
  obtain ⟨a,⟨e⟩⟩ := polarCutPoint295 {p | p ∈ E} d b hb
  refine ⟨a,e,?_⟩
  intro L _ g s
  let code : (cutFamily {p | p ∈ E} d).points b ↪ (J × Fin d → K) :=
    ⟨fun x => (e x).val,fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨s.map (code.trans (coords g)),Finset.card_map _,?_⟩
  intro y hy
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hy
  have eq : Sum.elim (g ∘ a) (coords g (code x)) = coords g (Sum.elim a (code x)) := by
    funext i
    cases i <;> rfl
  change satisfies _ _ (Sum.elim (g ∘ a) (coords g (code x)))
  rw [eq]
  exact preserve g (rootEquations E d) [separableOpen K J d] _
    (rootEquations_satisfies E d a (code x) (e x).property)

#print axioms polarCutDistinctExt302
end Q473Plus.Effect.Degree
