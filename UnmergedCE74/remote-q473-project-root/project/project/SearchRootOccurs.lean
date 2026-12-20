import SearchRootCutPoint
import SearchRootCoordinates
import SearchRootEquations
import SearchRootSample
namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.FiniteProof.Extend19
variable {K J : Type} [Field K] [Finite J]
    (E : List (MvPolynomial J K)) (d : ℕ)

theorem cutFibreOccurs (m : ℕ)
    (h : (cutRanked {p | p ∈ E} d).family.occurs m) :
    fibreOccurs (fun _ : Unit => K) (fun _ => rootEquations E d)
      (fun _ => [separableOpen K J d]) () m := by
  obtain ⟨a,s,card,hs⟩ := coefficient_sample _ d m
    (cut_occurs_coeff _ d m h) (coefficient_coordinates _ d)
  exact ⟨a,s,card,fun x hx => rootEquations_satisfies E d a x (hs x hx)⟩

theorem cutTaggedOccurs {α : Type} (F : α → Type) [∀ a, Field (F a)]
    (eqs neq : ∀ a, List (MvPolynomial (Fin d ⊕ J × Fin d) (F a)))
    (a : α) (f : K →+* F a)
    (he : eqs a = (rootEquations E d).map (MvPolynomial.map f))
    (hn : neq a = [MvPolynomial.map f (separableOpen K J d)])
    (m : ℕ) (h : (cutRanked {p | p ∈ E} d).family.occurs m) :
    fibreOccurs F eqs neq a m := by
  obtain ⟨base,s,rfl,hs⟩ := cutFibreOccurs E d m h
  refine ⟨f ∘ base,s.map (coords f),(Finset.card_map _).symm,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
  have e : Sum.elim (f ∘ base) (coords f x) = coords f (Sum.elim base x) := by
    funext i
    cases i <;> rfl
  rw [he,hn,e]
  exact preserve f (rootEquations E d) [separableOpen K J d] _ (hs x hx)

#print axioms cutTaggedOccurs
end Q473Plus.Effect.Degree
