import NativeZeroLift

namespace Q473Plus.Lie.Grid
open Greenberg Greenberg.RawOps Q473Plus.Effect.Atlas MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]
variable {p : ℕ} [Fact p.Prime]

theorem actual_polynomial_reduction {k : ℕ} (x : σ → ℤ_[p]) (f : MvPolynomial σ ℤ) :
    PadicInt.toZModPow k (intEval x f) =
      eval₂Hom (Int.castRingHom (ZMod (p^k))) (fun i => PadicInt.toZModPow k (x i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [intEval]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f j hf =>
    simp only [map_mul, hf]
    simp [intEval]

theorem actual_system_zero_iff {k : ℕ} (x : σ → ℤ_[p]) (F : List (Formula ℤ σ)) :
    (∀ f ∈ F, (p : ℤ_[p])^k ∣ valueAt x f) ↔
      ∀ f ∈ F, eval₂Hom (Int.castRingHom (ZMod (p^k)))
        (fun i => PadicInt.toZModPow k (x i)) (poly id f) = 0 := by
  apply forall_congr'
  intro f
  apply forall_congr'
  intro _
  rw [← actual_polynomial_reduction (k := k) x (poly id f),
    ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  all_goals rfl

end Q473Plus.Lie.Grid

