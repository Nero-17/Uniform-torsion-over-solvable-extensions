import Q473Plus.Effect.PolarizedFamily
import Q473Plus.Effect.PointRadical
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω J : Type} [Field k] [Field Ω] [Algebra k Ω] {l p : ℕ}

def coneQuery (one : R) (a : Fin l → Formula (R ⊕ Fin p) J) : Query R (Fin p ⊕ J) :=
  .atom (matrixAll one fun i => .zero ((a i).recode
    (Sum.elim Formula.coeff (fun j => .var (.inl j))) (fun j => .var (.inr j))))

noncomputable def coneIdeal (c : R → k) (a : Fin l → Formula (R ⊕ Fin p) J)
    (x : Fin p → Ω) :=
  (Ideal.span (Set.range fun i => (a i).poly (familyCoeff c x))).radical

theorem coneIdeal_radical (c : R → k) (a : Fin l → Formula (R ⊕ Fin p) J)
    (x : Fin p → Ω) : (coneIdeal c a x).IsRadical := Ideal.radical_isRadical _

theorem coneQuery_spec [Finite J] [IsAlgClosed Ω] (c : R → k) (one : R)
    (a : Fin l → Formula (R ⊕ Fin p) J) (x : Fin p → Ω) (z : J → Ω) :
    holds c (coneQuery one a) (Sum.elim x z) ↔ z ∈ zeroLocus Ω (coneIdeal c a x) := by
  have eq (D : Ideal (MvPolynomial J Ω)) : zeroLocus Ω D.radical = zeroLocus Ω D := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω)]
    exact le_antisymm (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus D))
      (zeroLocus_vanishingIdeal_le _)
  rw [coneQuery,holds,matrixAll_spec,coneIdeal,eq,zeroLocus_span]
  simp only [Set.mem_setOf_eq,Set.forall_mem_range]
  apply forall_congr'
  intro i
  rw [Test.holds,Formula.recode_eval (familyCoeff c x) c _ _ _ (by
    intro b; cases b <;> simp [familyCoeff,Formula.poly])]
  simp [Formula.poly]
end Q473Plus.Effect.Atlas.Query
