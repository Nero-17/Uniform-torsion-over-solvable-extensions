import ResidueLift

namespace Q473Plus.Lie.Grid
open Greenberg Greenberg.RawOps Q473Plus.Effect.Atlas MvPolynomial

variable {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]
variable {p : ℕ} [Fact p.Prime]

theorem reduce_canonical_intEval {k : ℕ} (x : σ → ZMod (p^k))
    (f : MvPolynomial σ ℤ) :
    PadicInt.toZModPow k (intEval (fun i => ((x i).val : ℤ_[p])) f) =
      eval₂Hom (Int.castRingHom (ZMod (p^k))) x f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [intEval]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f j hf =>
    simp only [map_mul, hf]
    simp [intEval, ZMod.natCast_zmod_val]

theorem greenberg_native_zero_lift (F : List (Formula ℤ σ)) (n : ℕ) (hn : 0 < n)
    (x : σ → ZMod (p ^ (greenbergPrecision F * n)))
    (hx : ∀ f ∈ F, eval₂Hom (Int.castRingHom (ZMod (p ^ (greenbergPrecision F * n))))
      x (poly id f) = 0) :
    ∃ y : σ → ℤ_[p], (∀ i, PadicInt.toZModPow n (y i) = ((x i).val : ZMod (p^n))) ∧
      ∀ f ∈ F, valueAt y f = 0 := by
  apply greenberg_residue_lift F p n hn x
  intro f hf
  exact (reduce_canonical_intEval (p := p) x (poly id f)).trans (hx f hf)

end Q473Plus.Lie.Grid
