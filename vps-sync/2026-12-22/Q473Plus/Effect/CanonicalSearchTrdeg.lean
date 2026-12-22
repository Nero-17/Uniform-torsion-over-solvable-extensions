import Q473Plus.Effect.GenericWedgeLine
import Q473Plus.Effect.FractionSection
import Q473Plus.Effect.MinorReflect
namespace Q473Plus.Effect.Payload
open Set Atlas LineProjector
variable {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R] {n : ℕ}
def canonicalSearchOfTrdeg [CharZero K] [DecidableEq R] [Encodable K] [Algebra.Smooth K R]
    (m : ℕ) {F : Type} [Field F] [Algebra K F] [Algebra R F]
    [IsScalarTower K R F] [IsFractionRing R F] (dim : Algebra.trdeg K F = m)
    (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (eqs : List (Formula K (Fin n))) (rel : relations x eqs) :
    {P : Matrix (Fin (Fintype.card (powersetCard (Fin n) m)))
       (Fin (Fintype.card (powersetCard (Fin n) m))) R //
      LineProjector P ∧
      Nonempty ((⋀[R]^m (KaehlerDifferential K R)) ≃ₗ[R] LinearMap.range P.mulVecLin) ∧
      Ideal.span (Set.range fun i : surviving P => P i i) = ⊤ ∧
      ∀ i : surviving P, P i i ≠ 0} := by
  let A := jacobianSearch x full eqs rel
  refine ⟨minorProjector A.val (subsetRows n m),?_⟩
  obtain ⟨t,sec,coeff⟩ := A.property.2
  have e := minor_range A.val (fun i => KaehlerDifferential.D K R (x i)) t sec coeff
    (subsetRows n m) (subsetNumbering n m) (fun _ _ => rfl)
  obtain ⟨q,qt,val⟩ := coordinate_section (fun i => KaehlerDifferential.D K R (x i)) t sec
  obtain ⟨q',t',qt',qv,tv⟩ := fraction_section F q t qt
  have h : LineProjector (minorProjector A.val (subsetRows n m)) := by
    apply minor_projector_reflect _ _ (algebraMap R F) (IsFractionRing.injective R F)
    refine generic_minor_line dim _ q' t' qt' ?_
    intro i j
    have eq : (Pi.single j 1 : Fin n → F) =
        (fun i => algebraMap R F ((Pi.single j 1 : Fin n → R) i)) := by
      ext l
      simp [Pi.single_apply,apply_ite]
    rw [eq,qv,tv,val,coeff]
    rfl
  exact ⟨h,e,h.surviving_cover,fun i => (Finset.mem_filter.mp i.property).2⟩
end Q473Plus.Effect.Payload
