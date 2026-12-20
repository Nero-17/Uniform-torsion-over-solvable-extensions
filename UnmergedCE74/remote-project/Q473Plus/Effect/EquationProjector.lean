import Q473Plus.Effect.SearchDimension
import Q473Plus.Effect.ProjectorEncoding
namespace Q473Plus.Effect.Payload
open Set Atlas LineProjector
variable {K R : Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [Algebra K R]
  {n : ℕ} [DecidableEq R] [Encodable K] [Algebra.Smooth K R]

def equationProjector (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (eqs : List (Formula K (Fin n))) (rel : relations x eqs) :
    Σ m : ℕ, {P : Matrix (Fin (Fintype.card (powersetCard (Fin n) m)))
       (Fin (Fintype.card (powersetCard (Fin n) m))) R //
      ringKrullDim R = m ∧ LineProjector P ∧
      Nonempty ((⋀[R]^m (KaehlerDifferential K R)) ≃ₗ[R] LinearMap.range P.mulVecLin) ∧
      Ideal.span (Set.range fun i : surviving P => P i i) = ⊤ ∧
      ∀ i : surviving P, P i i ≠ 0} := by
  let A := jacobianSearch x full eqs rel
  let test := fun m : ℕ => decide ((∑ i, A.val i i) = (m : R))
  have h : ∃ m, test m = true := by
    let d := searchDimension (F := FractionRing R) x full eqs rel
    obtain ⟨t,sec,coeff⟩ := A.property.2
    exact ⟨d.val,decide_eq_true (differential_trace A.val _ t sec coeff d.property.2)⟩
  let a := scan test h 0 (Nat.zero_le _)
  refine ⟨a.val,minorProjector A.val (subsetRows n a.val),?_⟩
  let d := searchDimension (F := FractionRing R) x full eqs rel
  exact ⟨d.property.1,(canonicalSearchOfTrdeg d.val d.property.2 x full eqs rel).property⟩

omit [IsDomain R] [Algebra.Smooth K R] [CharZero K] in
theorem encoded_transition {k : ℕ}
    (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (P : Matrix (Fin k) (Fin k) R) (h : LineProjector P)
    {S : Type} [CommRing S] (f : R →+* S)
    (i j l : Fin k) (u v : S) (hu : u * f (P i i) = 1) (hv : v * f (P j j) = 1) :
    let entry := fun a b => f (chartExpression x (projectorEncoding x full P a b).1)
    (∀ a : S, ((h.transport f).frame i u hu).symm ((h.transport f).frame j v hv a) =
      u * entry i j * a) ∧
    u * entry i j * (v * entry j i) = 1 ∧
    u * entry i j * (v * entry j l) = u * entry i l := by
  dsimp only
  simp_rw [fun a b => (projectorEncoding_eval x full P a b).1]
  exact ⟨(h.transport f).frame_change i j u v hu hv,
    (h.transport f).invertible i j u v hu hv,(h.transport f).cocycle i j l u v hv⟩
end Q473Plus.Effect.Payload
