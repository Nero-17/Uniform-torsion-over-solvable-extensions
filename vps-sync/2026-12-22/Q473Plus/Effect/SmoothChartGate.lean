import Q473Plus.Effect.JacobianQuotient
import Q473Plus.Effect.SmoothLiftCriterion
import Q473Plus.Effect.SplitGenerators
import Q473Plus.Effect.SquaredRelations
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K : Type} [Field K] {n : ℕ} (E : List (Formula K (Fin n)))

theorem smooth_generators :
    Algebra.Smooth K (MvPolynomial (Fin n) K ⧸ equationIdeal E) ↔
    ∃ G : Fin n → Formula K (Fin n),
      (∀ q ∈ E, (q.substitute G).poly id ∈ equationIdeal (squareEquations E)) ∧
      (∀ i, (Formula.sub (G i) (.var i)).poly id ∈ equationIdeal E) := by
  have aux (I : Ideal (MvPolynomial (Fin n) K)) (F : List (Formula K (Fin n)))
      (h : I = equationIdeal F) :
      let x := fun i => Ideal.Quotient.mkₐ K I (X i)
      Algebra.adjoin K (Set.range x) = ⊤ ∧ relations x F := by
    intro x
    have eq : aeval (R := K) x = Ideal.Quotient.mkₐ K I := by
      ext i : 1
      exact aeval_X x i
    constructor
    · rw [Algebra.adjoin_range_eq_range_aeval,eq]
      apply top_unique
      intro z _
      exact Ideal.Quotient.mkₐ_surjective K I z
    · unfold relations
      rw [eq,show RingHom.ker (Ideal.Quotient.mkₐ K I).toRingHom = I from Ideal.Quotient.mkₐ_ker K I]
      exact h
  have data := aux _ E rfl
  have square := aux _ _ (equationIdeal_squareEquations E).symm
  rw [Degree.smooth_lift_criterion _ (IsNoetherian.noetherian _)]
  exact split_generators _ _ E (squareEquations E) data.1 data.2 square.1 square.2
    (Ideal.Quotient.factorₐ K (Ideal.pow_le_self (by decide : 2 ≠ 0))) (fun _ => rfl)

abbrev SmoothChartDigits :=
  (Fin n → Formula K (Fin n)) ×
  (Fin E.length → Fin (squareEquations E).length → Formula K (Fin n)) ×
  (Fin n → Fin E.length → Formula K (Fin n))

variable [DecidableEq K] [Encodable K]
def smoothChartGate (m : ℕ) : Bool :=
  match Encodable.decode (α := SmoothChartDigits E) m with
  | none => false
  | some (G,B,C) =>
    decide ((∀ j, zeroCheck (squareEquations E) ((E.get j).substitute G) (B j) = true) ∧
      ∀ i, zeroCheck E (.sub (G i) (.var i)) (C i) = true)

theorem smoothChartGate_iff :
    (∃ m, smoothChartGate E m = true) ↔
    Algebra.Smooth K (MvPolynomial (Fin n) K ⧸ equationIdeal E) := by
  rw [smooth_generators]
  constructor
  · rintro ⟨m,hm⟩
    unfold smoothChartGate at hm
    cases h : Encodable.decode (α := SmoothChartDigits E) m with
    | none => simp [h] at hm
    | some w =>
      rcases w with ⟨G,B,C⟩
      simp only [h,decide_eq_true_eq] at hm
      refine ⟨G,?_,fun i => (zeroCheck_spec _ _).mp ⟨C i,hm.2 i⟩⟩
      rintro q hq
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hq
      exact (zeroCheck_spec _ _).mp ⟨B j,hm.1 j⟩
  · rintro ⟨G,hG,hx⟩
    choose B hB using fun j : Fin E.length =>
      (zeroCheck_spec (squareEquations E) ((E.get j).substitute G)).mpr
        (hG _ (List.get_mem _ _))
    choose C hC using fun i => (zeroCheck_spec E (.sub (G i) (.var i))).mpr (hx i)
    refine ⟨Encodable.encode (α := SmoothChartDigits E) (G,B,C),?_⟩
    simp only [smoothChartGate,Encodable.encodek,decide_eq_true_eq]
    exact ⟨hB,hC⟩

theorem validJacobianInput_smoothGate :
    ValidJacobianInput E ↔ IsDomain (MvPolynomial (Fin n) K ⧸ equationIdeal E) ∧
      ∃ m, smoothChartGate E m = true := by
  rw [validJacobianInput_iff_quotient,smoothChartGate_iff]
end Q473Plus.Effect.Payload
