import Q473Plus.Effect.GeometricChartGate
import Q473Plus.Effect.RefineEquations
namespace Q473Plus.Effect.Payload.StrataDecision
open Atlas Atlas.Query MvPolynomial
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}
def locus (E : List (Formula K (Fin n))) (x : Fin n → Ω) : Prop :=
  ∀ p ∈ E, aeval x (p.poly id) = 0

theorem split (E : List (Formula K (Fin n))) (f : Formula K (Fin n)) (x : Fin n → Ω) :
    (locus (f :: E) x ↔ locus E x ∧ aeval x (f.poly id) = 0) ∧
    ((∃ y : Fin (n+1) → Ω, y ∘ Fin.succ = x ∧ locus (refineEquations E f) y) ↔
      locus E x ∧ aeval x (f.poly id) ≠ 0) := by
  have aux (y : Fin (n+1) → Ω) (hy : y ∘ Fin.succ = x) :
      locus (refineEquations E f) y ↔ aeval x (f.poly id) * y 0 = 1 ∧ locus E x := by
    have hs (p : Formula K (Fin n)) :
        aeval y ((shiftFormula p).poly id) = aeval x (p.poly id) := by
      rw [shift_poly,aeval_rename,hy]
    simp [locus,refineEquations,Formula.poly,hs,sub_eq_zero]
  constructor
  · simp [locus,and_comm]
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨a,b⟩ := (aux y hy).mp h
    exact ⟨b,left_ne_zero_of_mul_eq_one a⟩
  · rintro ⟨h,hn⟩
    let y := Fin.cons (α := fun _ => Ω) (aeval x (f.poly id))⁻¹ x
    have hy : y ∘ Fin.succ = x := by funext i; simp [y]
    exact ⟨y,hy,(aux y hy).mpr ⟨by simp [y,hn],h⟩⟩

variable [DecidableEq K] [Encodable K] [IsAlgClosed Ω]
def gate (solve : Query K Empty → Bool) (E : List (Formula K (Fin n))) (f : Formula K (Fin n))
    (w : ℕ) : Bool := geometricChartGate solve (refineEquations E f) w

theorem gate_spec (solve : Query K Empty → Bool) (ref : SimmonsTowsner Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (E : List (Formula K (Fin n))) (f : Formula K (Fin n)) :
    (∃ w, gate solve E f w = true) ↔ ValidJacobianInput (refineEquations E f) ∧
      (chartIdealOver Ω (refineEquations E f)).IsPrime :=
  geometricChartGate_iff solve ref correct (Nat.succ_pos n) _

theorem strict (solve : Query K Empty → Bool) (ref : SimmonsTowsner Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (E : List (Formula K (Fin n))) (f : Formula K (Fin n)) (w : ℕ)
    (ok : gate solve E f w = true) :
    {x : Fin n → Ω | locus (f :: E) x} ⊂ {x : Fin n → Ω | locus E x} := by
  have hp := ((gate_spec solve ref correct E f).mp ⟨w,ok⟩).2
  obtain ⟨y,hy⟩ := (Degree.zeroLocusProduct_nonempty _).mp hp.ne_top
  have h : locus (refineEquations E f) y := by
    intro p hmem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hmem
    have he (p : Formula K (Fin (n+1))) : aeval y (p.poly id) = MvPolynomial.eval y (p.poly (algebraMap K Ω)) := by
      induction p <;> simp_all only [Formula.poly, map_add, map_mul, map_sub, aeval_X, eval_X, aeval_C, eval_C, id_eq]
    rw [he]
    exact hy i
  have hx := (split E f (y ∘ Fin.succ)).2.mp ⟨y,rfl,h⟩
  exact ⟨fun x h => ((split E f x).1.mp h).1,
    fun sub => hx.2 ((split E f _).1.mp (sub hx.1)).2⟩
end Q473Plus.Effect.Payload.StrataDecision
