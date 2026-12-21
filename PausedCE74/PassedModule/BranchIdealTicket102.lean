import BranchFactorTicket100
import BranchGraph102
import BranchScale101
namespace Q473Plus.Effect.FiniteProof
open Extend19 Lift19
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {I : Type} (J : I → Type) [∀ i, DecidableEq (J i)] {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

def branchRename102 {x y : WidthKey I D}
    (base : baseIndex y ≃ baseIndex x ⊕ Fin 1) (point : pointIndex J y ≃ pointIndex J x) :
    baseIndex x ⊕ pointIndex J x → baseIndex y ⊕ pointIndex J y :=
  Sum.map (fun j => base.symm (.inl j)) point.symm

theorem branchIdealTicket102 [DecidableEq (wideNode J D)] (l : ℕ) [CharZero (F l)] (Ω : Type)
    [Field Ω] [Algebra (F l) Ω] [IsAlgClosure (F l) Ω]
    {x y : WidthKey I D} [Encodable (pointIndex J x → F l)]
    (e : ℕ ≃ (Fin 1 → F l)) (d : ℕ)
    (p q : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (p' q' : List (EquationCode (baseIndex y ⊕ pointIndex J y)))
    (base : baseIndex y ≃ baseIndex x ⊕ Fin 1) (point : pointIndex J y ≃ pointIndex J x)
    (a b : MvPolynomial (baseIndex x ⊕ pointIndex J x) (F l))
    (P : (baseIndex x → F l) → Polynomial (F l))
    (monic : ∀ u, (P u).Monic) (deg : ∀ u, (P u).natDegree ≤ d)
    (den : b ∈ q.map (decodeEquation (layerCoeff F cs f N l)))
    (root : ∀ u v, satisfies (p.map (decodeEquation (layerCoeff F cs f N l)))
        (q.map (decodeEquation (layerCoeff F cs f N l))) (Sum.elim u v) →
        (P u).eval (MvPolynomial.eval (Sum.elim u v) a / MvPolynomial.eval (Sum.elim u v) b) = 0)
    (zero : ∀ g ∈ p'.map (decodeEquation (layerCoeff F cs f N l)),
      g ∈ Ideal.span (branchGraph102 (branchRename102 J base point) (.inl (base.symm (.inr 0)))
        (p.map (decodeEquation (layerCoeff F cs f N l))) a b))
    (unitTest : ∀ g ∈ q'.map (decodeEquation (layerCoeff F cs f N l)),
      ∃ u ∈ q.map (decodeEquation (layerCoeff F cs f N l)), ∃ t,
        g * t - MvPolynomial.rename (branchRename102 J base point) u ∈
        Ideal.span (branchGraph102 (branchRename102 J base point) (.inl (base.symm (.inr 0)))
          (p.map (decodeEquation (layerCoeff F cs f N l))) a b)) :
    ∃ table : List (wideNode J D × ℕ × wideNode J D),
      (∀ a j b, (a,j,b) ∈ table → Branches19Tables (wideOccurs J F cs f N) a j b) ∧
      ∃ t, branches19Check (branchLookup80 table) ⟨x,l,p,q⟩
        (.branches d (.inr ⟨y,l,p',q'⟩)) t = true := by
  apply branchFactorTicket100 J F cs f N l Ω (x := x) (y := y) e d p q p' q' base point
    (fun u v => MvPolynomial.eval (Sum.elim u v) a)
    (fun u v => MvPolynomial.eval (Sum.elim u v) b) P monic deg
  intro u v hv
  have ne := hv.2 b den
  refine ⟨ne,branchScale101 _ _ _ ne (root u v hv),?_⟩
  intro z hz
  let coords := Sum.elim (Sum.elim u z ∘ base) (v ∘ point)
  have pull : coords ∘ branchRename102 J base point = Sum.elim u v := by
    funext j
    cases j <;> simp [coords,branchRename102]
  have sat := branchGraphEval102 (branchRename102 J base point) (.inl (base.symm (.inr 0)))
    _ _ a b _ coords pull hv (by simpa [coords] using hz) _ _ zero unitTest
  exact ⟨fun g hg => ⟨0,by simpa using sat.1 g hg⟩,
         fun g hg => ⟨0,by simpa using sat.2 g hg⟩⟩

#print axioms branchIdealTicket102
end Q473Plus.Effect.FiniteProof
