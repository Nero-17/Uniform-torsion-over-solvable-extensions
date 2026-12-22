import Q473Plus.Effect.ScanProjector
import Q473Plus.Effect.FormulaJacobian
import Q473Plus.Effect.JacobianExact
namespace Q473Plus.Effect.Payload
open Atlas
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}

def jacobianSearch [DecidableEq R] [Encodable K] [Algebra.Smooth K R]
    (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (eqs : List (Formula K (Fin n))) (rel : relations x eqs) :
    {P : Matrix (Fin n) (Fin n) R // P * P = P ∧
      ∃ t : KaehlerDifferential K R →ₗ[R] (Fin n → R),
        (∀ y, ∑ i, t y i • KaehlerDifferential.D K R (x i) = y) ∧
        ∀ i j, t (KaehlerDifferential.D K R (x j)) i = P i j} := by
  let B := Matrix.of fun i (j : Fin eqs.length) => chartPartial x i (eqs.get j)
  have presented : ∃ q : (Fin n → R) →ₗ[R] KaehlerDifferential K R, Function.Surjective q ∧
      LinearMap.range B.mulVecLin = LinearMap.ker q ∧
        ∀ i, q (Pi.single i 1) = KaehlerDifferential.D K R (x i) := by
    obtain ⟨P,hv,hr⟩ := formula_presentation x full eqs rel
    have h := jacobian_exact P
    simp_rw [hv,hr,← chartPartial_eq] at h
    exact h
  have hit : ∃ X : Matrix (Fin eqs.length) (Fin n) R, B * X * B = B := by
    obtain ⟨q,s,h,_⟩ := presented
    exact matrix_inner_inverse B q s h
  let X := scanInverse (chartEnum (K := K) x) (chartEnum_onto x full) B hit
  exact ⟨1 - B * X.val, (scan_projector x full B
    (fun i => KaehlerDifferential.D K R (x i)) presented).property⟩

end Q473Plus.Effect.Payload
