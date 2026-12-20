import NativeZeroLift
import Lift2108

namespace Q473Plus.Lie.Grid
open Greenberg Greenberg.RawOps Q473Plus.Effect.Atlas MvPolynomial

theorem lift_closed_stratum_native
    {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]
    (F : List (Formula ℤ σ)) (q : Formula ℤ σ)
    (p : ℕ) [Fact p.Prime] (c t : ℕ) (hc : 0 < c)
    (x : σ → ZMod (p ^ (greenbergPrecision (q :: F) * (20*c*(t+1)))))
    (hx : ∀ a ∈ q :: F, eval₂Hom (Int.castRingHom
      (ZMod (p ^ (greenbergPrecision (q :: F) * (20*c*(t+1))))))
      x (poly id a) = 0) :
    ∃ y : σ → ℤ_[p], valueAt y q = 0 ∧ (∀ a ∈ F, valueAt y a = 0) ∧
      (∀ i, PadicInt.toZModPow (20*c*(t+1)) (y i) =
        ((x i).val : ZMod (p^(20*c*(t+1))))) ∧
      (∀ f : MvPolynomial σ ℤ, ∀ k ≤ 20*c*(t+1),
        PadicInt.toZModPow k (intEval y f) =
          PadicInt.toZModPow k (intEval (fun i => ((x i).val : ℤ_[p])) f)) ∧
      (∀ f : MvPolynomial σ ℤ,
        PadicInt.toZModPow (t+1) (intEval (fun i => ((x i).val : ℤ_[p])) f) ≠ 0 →
        PadicInt.toZModPow (t+1) (intEval y f) ≠ 0) := by
  apply lift_closed_stratum_residue F q p c t hc x
  intro a ha
  exact (reduce_canonical_intEval (p := p)
    (k := greenbergPrecision (q :: F) * (20*c*(t+1))) x (poly id a)).trans (hx a ha)

end Q473Plus.Lie.Grid
