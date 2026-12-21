import BranchIndex97
import BranchSelectChecked98
namespace Q473Plus.Effect.FiniteProof
open Extend19 Lift19
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {I : Type} (J : I → Type) [∀ i, DecidableEq (J i)] {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

theorem branchFactorTicket100 [DecidableEq (wideNode J D)] (l : ℕ) [CharZero (F l)] (Ω : Type)
    [Field Ω] [Algebra (F l) Ω] [IsAlgClosure (F l) Ω]
    {x y : WidthKey I D} [Encodable (pointIndex J x → F l)]
    (e : ℕ ≃ (Fin 1 → F l)) (d : ℕ)
    (p q : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (p' q' : List (EquationCode (baseIndex y ⊕ pointIndex J y)))
    (base : baseIndex y ≃ baseIndex x ⊕ Fin 1) (point : pointIndex J y ≃ pointIndex J x)
    (num den : (baseIndex x → F l) → (pointIndex J x → F l) → F l)
    (P : (baseIndex x → F l) → Polynomial (F l))
    (monic : ∀ u, (P u).Monic) (deg : ∀ u, (P u).natDegree ≤ d)
    (identities : ∀ u v, satisfies (p.map (decodeEquation (layerCoeff F cs f N l)))
        (q.map (decodeEquation (layerCoeff F cs f N l))) (Sum.elim u v) →
      den u v ≠ 0 ∧
      (∃ Q : Polynomial (F l), Polynomial.C (den u v) * P u =
        (Polynomial.C (den u v) * Polynomial.X - Polynomial.C (num u v)) * Q) ∧
      ∀ z : Fin 1 → F l, den u v * z 0 = num u v →
        let coords := Sum.elim (Sum.elim u z ∘ base) (v ∘ point)
        (∀ g ∈ p'.map (decodeEquation (layerCoeff F cs f N l)),
          ∃ k : ℕ, den u v ^ k * MvPolynomial.eval coords g = 0) ∧
        (∀ g ∈ q'.map (decodeEquation (layerCoeff F cs f N l)),
          ∃ k : ℕ, den u v ^ k * MvPolynomial.eval coords g ≠ 0)) :
    ∃ table : List (wideNode J D × ℕ × wideNode J D),
      (∀ a j b, (a,j,b) ∈ table → Branches19Tables (wideOccurs J F cs f N) a j b) ∧
      ∃ t, branches19Check (branchLookup80 table) ⟨x,l,p,q⟩
        (.branches d (.inr ⟨y,l,p',q'⟩)) t = true := by
  have cert : Branches19Tables (wideOccurs J F cs f N) ⟨x,l,p,q⟩ d ⟨y,l,p',q'⟩ := by
    apply branchSelectChecked98 J F cs f N l (Ω := Ω) (x := x) (y := y)
      e d p q p' q' base point num den P monic deg
    intro u v hv
    obtain ⟨ne,⟨Q,factor⟩,clear⟩ := identities u v hv
    refine ⟨ne,?_,clear⟩
    have ev := congrArg (Polynomial.aeval (algebraMap (F l) Ω (num u v / den u v))) factor
    have eq : den u v * (num u v / den u v) = num u v := by
      rw [mul_comm,div_mul_cancel₀ _ ne]
    simp only [map_mul,map_sub,Polynomial.aeval_C,Polynomial.aeval_X] at ev
    rw [← map_mul (algebraMap (F l) Ω) (den u v) (num u v / den u v),eq,sub_self,zero_mul] at ev
    exact (mul_eq_zero.mp ev).resolve_left ((map_ne_zero_iff _ (algebraMap (F l) Ω).injective).mpr ne)
  refine ⟨[(⟨x,l,p,q⟩,d,⟨y,l,p',q'⟩)],?_,0,?_⟩
  · intro a j b h
    simp only [List.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    exact cert
  · rw [branchTicket80_iff,branchLookup80_iff]
    rfl

#print axioms branchFactorTicket100
end Q473Plus.Effect.FiniteProof
