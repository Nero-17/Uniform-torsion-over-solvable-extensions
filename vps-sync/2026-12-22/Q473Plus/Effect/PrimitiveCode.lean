import Q473Plus.Effect.GeneratedPair
namespace Q473Plus.Effect.Payload
open Polynomial
abbrev Coeff := List (ℤ × ℕ)
variable {K L : Type} [Field K] [Field L]
def value (α : K) (p : Coeff) : K := p.foldr (fun r y => r.1 / (r.2 : K) + α * y) 0

theorem value_map (α : K) (p : Coeff) [Algebra K L] :
    value (algebraMap K L α) p = algebraMap K L (value α p) := by
  induction p with
  | nil => simp [value]
  | cons a p ih =>
    unfold value at *
    rw [List.foldr_cons,List.foldr_cons,ih]
    simp

def rat (a : ℚ) : ℤ × ℕ := (a.num,a.den)
theorem value_cons [CharZero K] (α : K) (a : ℚ) (p : Coeff) :
    value α (rat a :: p) = algebraMap ℚ K a + α * value α p := by
  simp only [value,rat,List.foldr_cons,eq_ratCast,Rat.cast_def]

theorem poly_code [CharZero K] (α : K) (p : Polynomial ℚ) :
    ∃ c : Coeff, value α c = aeval α p := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact ⟨[],by simp [value]⟩
  | MC p a _ _ ih =>
    obtain ⟨c,hc⟩ := ih
    rw [map_add,aeval_C,← hc]
    cases c with
    | nil => exact ⟨[rat a],by rw [value_cons];simp [value]⟩
    | cons x xs =>
      refine ⟨rat ((x.1:ℚ) / x.2 + a) :: xs,?_⟩
      rw [value_cons,map_add,map_div₀,map_intCast,map_natCast]
      unfold value
      rw [List.foldr_cons]
      ring
  | MX p _ ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨rat 0 :: c,by rw [value_cons,hc,map_mul,aeval_X,map_zero,zero_add,mul_comm]⟩

def encode [NumberField K] [DecidableEq K] (α : K)
    (gen : IntermediateField.adjoin ℚ {α} = ⊤) (y : K) :
    {c : Coeff // value α c = y} := by
  let decode := fun k => (Encodable.decode (α := Coeff) k).getD []
  have onto : Function.Surjective decode := fun c => ⟨Encodable.encode c,by
    simp only [decode,Encodable.encodek,Option.getD_some]⟩
  have hit : ∃ c : Coeff, decide (value α c = y) = true := by
    have hy : y ∈ Algebra.adjoin ℚ ({α} : Set K) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (IsAlgebraic.of_finite ℚ α),gen]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨p,hp⟩ := hy
    obtain ⟨c,hc⟩ := poly_code α p
    exact ⟨c,decide_eq_true (hc.trans hp)⟩
  let sol := certificate decode onto _ hit
  exact ⟨sol.val,of_decide_eq_true sol.property⟩
end Q473Plus.Effect.Payload
