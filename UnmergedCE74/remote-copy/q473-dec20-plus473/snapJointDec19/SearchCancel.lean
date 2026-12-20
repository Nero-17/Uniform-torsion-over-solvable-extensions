import SearchDegree
import SearchPseudo
namespace Q473Plus.Effect.FiniteProof
open Atlas Polynomial
variable {R I F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

def cancelCoeffs (zero : R) (u v : List (Formula R I)) (a b : Formula R I) :=
  addCoeffs ((u ++ [a]).map (Formula.mul b))
    (negCoeffs zero (List.replicate (u.length - v.length) (.coeff zero) ++
      (v ++ [b]).map (Formula.mul a)))

theorem shift_coeffs (zero : R) (c : R → F) (hz : c zero = 0) (x : I → Ω)
    (n : ℕ) (l : List (Formula R I)) :
    coeffPoly c x (List.replicate n (.coeff zero) ++ l) = X ^ n * coeffPoly c x l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,coeffPoly,ih,pow_succ']
    simp [Formula.poly,hz,mul_assoc]

theorem cancelCoeffs_spec (zero : R) (c : R → F) (hz : c zero = 0) (x : I → Ω)
    (u v : List (Formula R I)) (a b : Formula R I)
    (ha : MvPolynomial.aeval x (a.poly c) ≠ 0) (hb : MvPolynomial.aeval x (b.poly c) ≠ 0) :
    coeffPoly c x (cancelCoeffs zero u v a b) =
      pseudoStep (coeffPoly c x (u ++ [a])) (coeffPoly c x (v ++ [b])) := by
  obtain ⟨_,du,lu⟩ := coeffPoly_degree c x u a ha
  obtain ⟨_,dv,lv⟩ := coeffPoly_degree c x v b hb
  rw [cancelCoeffs,coeffPoly_add,coeffPoly_scale,coeffPoly_neg zero c hz,
    shift_coeffs zero c hz,coeffPoly_scale,pseudoStep,du,dv,lu,lv]
  ring
#print axioms cancelCoeffs_spec
end Q473Plus.Effect.FiniteProof
