import HilbertFinitePresentation
import Q473Plus.Effect.FiniteRelations

namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial

theorem hilbert_formula_presentation (K A : Type) [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] :
    ∃ n : ℕ, ∃ x : Fin n → A, ∃ E : List (Formula K (Fin n)),
      Algebra.adjoin K (Set.range x) = ⊤ ∧ relations x E := by
  classical
  obtain ⟨n,x,s,full,hs⟩ := hilbert_finite_presentation K A
  choose f hf using fun p : MvPolynomial (Fin n) K => formula_surj p
  refine ⟨n,x,s.toList.map f,full,?_⟩
  unfold relations
  refine hs.symm.trans ?_
  congr 1
  ext p
  simp only [Set.mem_image,Set.mem_setOf_eq,List.mem_map,Finset.mem_toList]
  constructor
  · intro h
    exact ⟨f p,⟨p,h,rfl⟩,hf p⟩
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    rw [hf]
    exact hq

end Q473Plus.Effect.Payload
