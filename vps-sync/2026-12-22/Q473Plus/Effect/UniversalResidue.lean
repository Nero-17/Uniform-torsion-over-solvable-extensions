import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Algebra.MvPolynomial.Eval

namespace Q473Plus.Effect.Degree
open Polynomial
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {e : ℕ}

noncomputable def vectorPoly {R : Type} [CommRing R] (v : Fin e → R) : Polynomial R :=
  ∑ i : Fin e, C (v i) * X ^ i.val

noncomputable def universalMonic (K ι : Type) [Field K] (e : ℕ) :
    Polynomial (MvPolynomial (Fin e ⊕ ι × Fin e) K) :=
  X ^ e + vectorPoly (fun i : Fin e => MvPolynomial.X (.inl i))

theorem universalMonic_monic : (universalMonic K ι e).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

noncomputable def universalCoordinates (K : Type) [Field K] (e : ℕ) (j : ι) :
    Polynomial (MvPolynomial (Fin e ⊕ ι × Fin e) K) :=
  vectorPoly (fun i : Fin e => MvPolynomial.X (.inr (j,i)))

noncomputable def universalResidue (e : ℕ) (F : MvPolynomial ι K) :=
  (MvPolynomial.aeval (universalCoordinates K e) F) %ₘ universalMonic K ι e

theorem map_vectorPoly {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : Fin e → R) : (vectorPoly v).map φ = vectorPoly (fun i => φ (v i)) := by
  simp [vectorPoly,Polynomial.map_sum]

theorem universalResidue_map (z : Fin e ⊕ ι × Fin e → L) (F : MvPolynomial ι K) :
    (universalResidue e F).map (MvPolynomial.aeval z).toRingHom =
      (MvPolynomial.aeval (fun j => vectorPoly (fun i : Fin e => z (.inr (j,i)))) F) %ₘ
        (X ^ e + vectorPoly (fun i : Fin e => z (.inl i))) := by
  let φ : MvPolynomial (Fin e ⊕ ι × Fin e) K →ₐ[K] L := MvPolynomial.aeval z
  have comp : (Polynomial.mapAlgHom φ).comp (MvPolynomial.aeval (universalCoordinates K e)) =
      MvPolynomial.aeval (R := K) (fun j => vectorPoly (fun i : Fin e => z (.inr (j,i)))) := by
    ext j : 1
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    change (universalCoordinates K e j).map φ.toRingHom = _
    simp [universalCoordinates,map_vectorPoly,φ]
  have hm : (universalMonic K ι e).map φ.toRingHom =
      X ^ e + vectorPoly (fun i : Fin e => z (.inl i)) := by
    simp [universalMonic,map_vectorPoly,φ]
  unfold universalResidue
  rw [Polynomial.map_modByMonic _ universalMonic_monic,hm,← comp]
  rfl

end Q473Plus.Effect.Degree
