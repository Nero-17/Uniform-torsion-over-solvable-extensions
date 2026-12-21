import BranchWideOccurrence98
import BranchIndex97
import Q473StrataEncodeBranchNative110
import Q473StrataRenameOccNative111
namespace Q473Plus.Effect.FiniteProof
open Extend19 Lift19
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {I : Type} (J : I → Type) [∀ i, DecidableEq (J i)] {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

theorem wideRowNative111 (l : ℕ) [CharZero (F l)] {Ω : Type}
    [Field Ω] [Algebra (F l) Ω] [IsAlgClosure (F l) Ω]
    {x y : WidthKey I D} [Encodable (pointIndex J x → F l)] [DecidableEq (wideNode J D)]
    (e : ℕ ≃ (Fin 1 → F l)) (d : ℕ)
    (p q : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (base : baseIndex y ≃ baseIndex x ⊕ Fin 1) (point : pointIndex J y ≃ pointIndex J x)
    (hc : Function.Surjective (layerCoeff F cs f N l))
    (P : Polynomial (MvPolynomial (baseIndex x) (F l))) (hp : P.Monic) (hd : P.natDegree ≤ d)
    (z : MvPolynomial (baseIndex x ⊕ pointIndex J x) (F l))
    (hz : P.eval₂ (MvPolynomial.rename (Sum.inl : baseIndex x → baseIndex x ⊕ pointIndex J x)
      (R := F l)).toRingHom z ∈ Ideal.span {g | g ∈ p.map (decodeEquation (layerCoeff F cs f N l))}) :
    let a : wideNode J D := ⟨x,l,p,q⟩
    ∃ b : wideNode J D, b.1 = y ∧ b.2.1 = l ∧ Branches19Tables (wideOccurs J F cs f N) a d b ∧
      ∀ rows : List (wideNode J D × ℕ × wideNode J D), ∃ t,
        branches19Check (branchLookup80 (branchCommon83 ((a,d,b)::rows))) a
          (.branches d (.inr b)) t = true := by
  classical
  intro a
  let c := layerCoeff F cs f N l
  obtain ⟨s,t,hbranch⟩ := encodeBranchNative110 (Ω := Ω) e c hc p q P hp d hd z hz
  obtain ⟨p',q',heq⟩ := renameOccNative111 c hc s t base point
  let b : wideNode J D := ⟨y,l,p',q'⟩
  have ha : wideOccurs J F cs f N a = tableOcc c p q :=
    branchWideOccurrence98 J F cs f N ⟨x,l,p,q⟩
  have hb : wideOccurs J F cs f N b = tableOcc c s t :=
    (branchWideOccurrence98 J F cs f N ⟨y,l,p',q'⟩).trans heq
  refine ⟨b,rfl,rfl,(hbranch (wideOccurs J F cs f N) a b ha hb).1,?_⟩
  intro rows
  let targets := (a,d,b) :: rows
  refine ⟨(branchCommon83 targets).idxOf (a,d,b), ?_⟩
  exact (branchTicket97_iff targets a _ d b).mpr ⟨by simp [targets],rfl⟩
end Q473Plus.Effect.FiniteProof

