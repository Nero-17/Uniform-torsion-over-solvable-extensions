import BranchSelector98
import BranchRootDegree98
import BranchWideOccurrence98
namespace Q473Plus.Effect.FiniteProof
open Extend19 Lift19
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {I : Type} (J : I → Type) [∀ i, DecidableEq (J i)] {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

theorem branchSelectChecked98 (l : ℕ) [CharZero (F l)] {Ω : Type}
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
      Polynomial.aeval (algebraMap (F l) Ω (num u v / den u v)) (P u) = 0 ∧
      ∀ z : Fin 1 → F l, den u v * z 0 = num u v →
        let coords := Sum.elim (Sum.elim u z ∘ base) (v ∘ point)
        (∀ g ∈ p'.map (decodeEquation (layerCoeff F cs f N l)),
          ∃ k : ℕ, den u v ^ k * MvPolynomial.eval coords g = 0) ∧
        (∀ g ∈ q'.map (decodeEquation (layerCoeff F cs f N l)),
          ∃ k : ℕ, den u v ^ k * MvPolynomial.eval coords g ≠ 0)) :
    Branches19Tables (wideOccurs J F cs f N) ⟨x,l,p,q⟩ d ⟨y,l,p',q'⟩ := by
  refine Branches19Tables.checked (Ω := Ω) e
    (layerCoeff F cs f N l) (layerCoeff F cs f N l) p q p' q'
    (branchWideOccurrence98 J F cs f N ⟨x,l,p,q⟩)
    (branchWideOccurrence98 J F cs f N ⟨y,l,p',q'⟩)
    (fun u z => Polynomial.aeval (z 0) (P u) = 0)
    (fun u v => quotientChart98 (num u v) (den u v)) base point
    (fun u => branchRootDegree98 (Ω := Ω) (P u) (monic u) (deg u)) ?_
  intro u v hv
  obtain ⟨ne,root,clear⟩ := identities u v hv
  refine ⟨quotientChart98_unique _ _ ne,?_,?_⟩
  · intro z hz
    have eq := ((quotientChart98_iff _ _ z).mp hz).2
    rw [eq]
    exact root
  · intro z hz
    have eq : z 0 = num u v / den u v :=
      (algebraMap (F l) Ω).injective ((quotientChart98_iff _ _ _).mp hz).2
    obtain ⟨zero,nonzero⟩ := clear z ((mul_comm _ _).trans ((eq_div_iff ne).mp eq))
    constructor
    · intro g hg
      obtain ⟨k,hk⟩ := zero g hg
      exact (mul_eq_zero.mp hk).resolve_left (pow_ne_zero k ne)
    · intro g hg h
      obtain ⟨k,hk⟩ := nonzero g hg
      exact hk (by rw [h,mul_zero])

#print axioms branchSelectChecked98
end Q473Plus.Effect.FiniteProof
