import Q473Plus.Effect.ConeQuery
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r p l : ℕ}

theorem cone_scale (c : R → k) (one : R)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r)) (x : Fin p → Ω)
    (hom : ∀ i, ∃ d, (((a i).recode Formula.coeff
      (fun j => .var j.2)).poly (familyCoeff c x)).IsHomogeneous d) :
    ∀ u : Fin r → Ω, holds c (coneQuery one a) (Sum.elim x (fun j => u j.2)) →
      ∀ t : Ω, t ≠ 0 → holds c (coneQuery one a) (Sum.elim x (fun j => (t • u) j.2)) := by
  have test (v : Fin r → Ω) :
      holds c (coneQuery one a) (Sum.elim x (fun j => v j.2)) ↔
      ∀ i, aeval v (((a i).recode Formula.coeff (fun j => .var j.2)).poly
        (familyCoeff c x)) = 0 := by
    rw [coneQuery, holds, matrixAll_spec]
    apply forall_congr'
    intro i
    rw [Test.holds, Formula.recode_eval (familyCoeff c x) c _ _ _ (by
      intro b; cases b <;> simp [familyCoeff, Formula.poly])]
    rw [Formula.recode_eval (familyCoeff c x) (familyCoeff c x) Formula.coeff
      (fun j : Fin 1 × Fin r => .var j.2) v (by intro b; simp [Formula.poly])]
    simp [Formula.poly]
  intro u hu t _
  apply (test _).mpr
  intro i
  obtain ⟨d,hd⟩ := hom i
  have scale {P : MvPolynomial (Fin r) Ω} (h : P.IsHomogeneous d)
      (z : aeval u P = 0) : aeval (t • u) P = 0 := by
    change eval₂ (algebraMap Ω Ω) u P = 0 at z
    change eval₂ (algebraMap Ω Ω) (t • u) P = 0
    rw [← eval_map] at z
    rw [← eval_map, (h.map (algebraMap Ω Ω)).eval_smul, z]
    simp
  exact scale hd ((test u).mp hu i)

end Q473Plus.Effect.Atlas.Query

