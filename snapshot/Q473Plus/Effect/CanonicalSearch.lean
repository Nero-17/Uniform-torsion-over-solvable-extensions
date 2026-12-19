import Q473Plus.Effect.WedgeCompound
namespace Q473Plus.Effect.Payload
open Set Atlas LineProjector
def subsetNumbering (n m : ℕ) :
    Fin (Fintype.card (powersetCard (Fin n) m)) ≃ powersetCard (Fin n) m := by
  letI : LinearOrder (powersetCard (Fin n) m) := LinearOrder.lift'
    (fun s : powersetCard (Fin n) m => s.val.sort (· ≤ ·)) (by
      intro s t h
      apply Subtype.ext
      simpa using congrArg List.toFinset h)
  exact (monoEquivOfFin _ rfl).toEquiv

def subsetRows (n m : ℕ) (i : Fin (Fintype.card (powersetCard (Fin n) m))) : Fin m → Fin n :=
  (subsetNumbering n m i).val.orderEmbOfFin (subsetNumbering n m i).property

variable {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R] {n : ℕ}
def canonicalSearch [DecidableEq R] [Encodable K] [Algebra.Smooth K R]
    (m : ℕ) [Module.Invertible R (⋀[R]^m (KaehlerDifferential K R))]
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
  obtain ⟨h,e⟩ := minor_projector_correct A.val
    (fun i => KaehlerDifferential.D K R (x i)) t sec coeff (subsetRows n m)
    (subsetNumbering n m) (fun _ _ => rfl)
  exact ⟨h,e,h.surviving_cover,fun i => (Finset.mem_filter.mp i.property).2⟩
end Q473Plus.Effect.Payload
