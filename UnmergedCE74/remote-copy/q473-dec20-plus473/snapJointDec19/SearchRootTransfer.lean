import SearchRootOccurs
namespace Q473Plus.Effect.FiniteProof.Extend19
open Degree
noncomputable def zeroPad {ι ι' K : Type} [Zero K] (e : ι ↪ ι') :
    (ι → K) ↪ (ι' → K) where
  toFun x := Function.extend e x (fun _ => 0)
  inj' := by
    intro x y h
    funext i
    have hi := congrFun h (e i)
    simpa only [e.injective.extend_apply] using hi

theorem cutOccursTransfer {K J α β ι : Type} [Field K] [Finite J]
    (E : List (MvPolynomial J K)) (d : ℕ)
    (F : α → Type) [∀ a, Field (F a)]
    (eqs neq : ∀ a, List (MvPolynomial (β ⊕ ι) (F a))) (a : α)
    (baseMap : (Fin d → K) → (β → F a))
    (pointMap : (J × Fin d → K) ↪ (ι → F a))
    (preserves : ∀ base x,
      satisfies (rootEquations E d) [separableOpen K J d] (Sum.elim base x) →
      satisfies (eqs a) (neq a) (Sum.elim (baseMap base) (pointMap x)))
    (m : ℕ) (h : (cutRanked {p | p ∈ E} d).family.occurs m) :
    fibreOccurs F eqs neq a m := by
  obtain ⟨base,s,rfl,hs⟩ := cutFibreOccurs E d m h
  refine ⟨baseMap base,s.map pointMap,(Finset.card_map _).symm,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
  exact preserves base x (hs x hx)
#print axioms cutOccursTransfer
end Q473Plus.Effect.FiniteProof.Extend19
