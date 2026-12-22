import Q473Plus.Effect.CanonicalSearchTrdeg
import Q473Plus.Effect.SectionTrace
import Q473Plus.Effect.AffineDimension
namespace Q473Plus.Effect.Payload
open Set Atlas LineProjector
variable {K R : Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [Algebra K R]
  {n : ℕ} {F : Type} [Field F] [Algebra K F] [Algebra R F]
  [IsScalarTower K R F] [IsFractionRing R F]

omit [IsDomain R] in
theorem differential_trace (P : Matrix (Fin n) (Fin n) R)
    (v : Fin n → KaehlerDifferential K R) (t : KaehlerDifferential K R →ₗ[R] (Fin n → R))
    (sec : ∀ y, ∑ i, t y i • v i = y) (coeff : ∀ i j, t (v j) i = P i j)
    {m : ℕ} (dim : Algebra.trdeg K F = m) : ∑ i, P i i = (m : R) := by
  obtain ⟨q,qt,val⟩ := coordinate_section v t sec
  obtain ⟨q',t',qt',qv,tv⟩ := fraction_section F q t qt
  have onto : Function.Surjective q' := fun y => ⟨t' y,LinearMap.congr_fun qt' y⟩
  let _ := Module.Finite.of_surjective q' onto
  apply IsFractionRing.injective R F
  rw [map_sum,map_natCast]
  have h := section_trace q' t' qt'
  rw [← differential_rank_of_trdeg dim] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i _
  have eq : (Pi.single i 1 : Fin n → F) =
      (fun j => algebraMap R F ((Pi.single i 1 : Fin n → R) j)) := by
    ext l
    simp [Pi.single_apply,apply_ite]
  rw [eq,qv,tv,val,coeff]

variable [DecidableEq R] [Encodable K] [Algebra.Smooth K R]

def searchDimension (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (eqs : List (Formula K (Fin n))) (rel : relations x eqs) :
    {m : ℕ // ringKrullDim R = m ∧ Algebra.trdeg K F = m} := by
  let A := jacobianSearch x full eqs rel
  let test := fun m : ℕ => decide ((∑ i, A.val i i) = (m : R))
  have h : ∃ m : ℕ, test m = true ∧ ringKrullDim R = m ∧ Algebra.trdeg K F = m := by
    obtain ⟨m,hd,ht⟩ := affine_dimension K R
    have dim : Algebra.trdeg K F = m := by
      rw [← trdeg_add_eq K R, ht,
        trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic F (nonZeroDivisors R)), add_zero]
    obtain ⟨t,sec,coeff⟩ := A.property.2
    exact ⟨m,decide_eq_true (differential_trace A.val _ t sec coeff dim),hd,dim⟩
  let a := scan test (by obtain ⟨m,hm,_⟩ := h; exact ⟨m,hm⟩) 0 (Nat.zero_le _)
  refine ⟨a.val,?_⟩
  obtain ⟨m,hm,hd⟩ := h
  have eq : (a.val : R) = m := (of_decide_eq_true a.property.1).symm.trans (of_decide_eq_true hm)
  have e : a.val = m := by
    apply (Nat.cast_injective (R := K))
    apply (algebraMap K R).injective
    simpa using eq
  exact e.symm ▸ hd
end Q473Plus.Effect.Payload
