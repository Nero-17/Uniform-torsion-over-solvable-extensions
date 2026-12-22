import Q473Plus.Effect.UniversalResidue
import Q473Plus.Effect.SeparableResultant
import Q473Plus.Effect.MonicCoeffs
import Q473Plus.Effect.CoordinateCoeffs

namespace Q473Plus.Effect.Degree
open Polynomial
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {e : ℕ}

noncomputable def separableOpen (K ι : Type) [Field K] (e : ℕ) :=
  resultant (universalMonic K ι e) (derivative (universalMonic K ι e)) e (e-1)

def encodeFibre (e : ℕ) (f : Polynomial L) (p : ι → Polynomial L) :
    Fin e ⊕ ι × Fin e → L :=
  Sum.elim (fun i => f.coeff i.val) (fun ji => (p ji.1).coeff ji.2.val)

theorem open_criterion (f : Polynomial L) (hm : f.Monic) (hd : f.natDegree = e)
    (p : ι → Polynomial L) :
    MvPolynomial.aeval (encodeFibre e f p) (separableOpen K ι e) ≠ 0 ↔ f.Separable := by
  let φ := (MvPolynomial.aeval (R := K) (encodeFibre e f p)).toRingHom
  have eq : (universalMonic K ι e).map φ = f := by
    simp only [universalMonic, Polynomial.map_add, Polynomial.map_pow, map_X, map_vectorPoly]
    simpa [φ, encodeFibre,vectorPoly] using monic_coeffs f hm hd
  change φ (resultant _ _ _ _) ≠ 0 ↔ _
  rw [← resultant_map_map, ← derivative_map, eq, separable_iff_fixed_resultant_ne_zero hm hd]

theorem fibre_equations (f : Polynomial L) (hm : f.Monic) (hd : f.natDegree = e)
    (p : ι → Polynomial L) (hp : ∀ i, (p i).degree < f.degree) (F : MvPolynomial ι K) :
    (∀ i : Fin e, MvPolynomial.aeval (encodeFibre e f p)
      ((universalResidue e F).coeff i.val) = 0) ↔ (MvPolynomial.aeval p F) %ₘ f = 0 := by
  let φ := (MvPolynomial.aeval (R := K) (encodeFibre e f p)).toRingHom
  have deg : f.degree = e := by rw [degree_eq_natDegree hm.ne_zero,hd]
  have eq : (universalResidue e F).map φ = (MvPolynomial.aeval p F) %ₘ f := by
    rw [universalResidue_map]
    have ep : (fun j => vectorPoly (fun i : Fin e => encodeFibre e f p (.inr (j,i)))) = p := by
      funext j
      exact coordinate_coeffs (p j) (by rw [← deg]; exact hp j)
    rw [ep,show X ^ e + vectorPoly (fun i : Fin e => encodeFibre e f p (.inl i)) = f from
      monic_coeffs f hm hd]
  have ec (i : Fin e) : MvPolynomial.aeval (encodeFibre e f p) ((universalResidue e F).coeff i.val) =
      ((MvPolynomial.aeval p F) %ₘ f).coeff i.val := by
    rw [← eq,coeff_map]; rfl
  simp only [ec]
  constructor
  · intro h
    have hdeg : ((MvPolynomial.aeval p F) %ₘ f).degree < e := by
      rw [← deg]; exact degree_modByMonic_lt _ hm
    exact (coordinate_coeffs _ hdeg).symm.trans (by simp [h])
  · intro h i; rw [h,coeff_zero]
end Q473Plus.Effect.Degree
