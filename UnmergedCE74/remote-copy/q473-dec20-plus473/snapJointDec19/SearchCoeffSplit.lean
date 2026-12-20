import SearchTrim
import SearchDegree
namespace Q473Plus.Effect.FiniteProof
open Atlas
variable {R I F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
def splitCoeffs (l : List (Formula R I)) (z : Test R I)
    (f : List (Formula R I) → Formula R I → Test R I) : Test R I :=
  trimCoeffs l fun q => match q.reverse with
    | [] => z
    | a :: t => f t.reverse a

theorem splitCoeffs_spec (c : R → F) (x : I → Ω) (l : List (Formula R I))
    (z : Test R I) (f : List (Formula R I) → Formula R I → Test R I)
    (P : Polynomial Ω → Prop)
    (nil : z.holds c x ↔ P 0)
    (cons : ∀ u a, MvPolynomial.aeval x (Formula.poly c a) ≠ 0 →
      ((f u a).holds c x ↔ P (coeffPoly c x (u ++ [a])))) :
    (splitCoeffs l z f).holds c x ↔ P (coeffPoly c x l) := by
  obtain ⟨q,hq,_,norm,h⟩ := trimCoeffs_spec c x l
  unfold splitCoeffs
  rw [h,hq]
  rcases norm with rfl | ⟨u,a,rfl,ha⟩
  · exact nil
  · simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.reverse_reverse] using (cons u a ha : (f u a).holds c x ↔ _)

#print axioms splitCoeffs_spec
end Q473Plus.Effect.FiniteProof
