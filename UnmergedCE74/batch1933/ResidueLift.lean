import ExactJoinLie19Effective

namespace Q473Plus.Lie.Grid
open Greenberg Q473Plus.Effect.Atlas

/-- CE74 1953. Evaluate the equations modulo the input precision on
canonical representatives. The output retains the prescribed residue. -/
theorem greenberg_residue_lift {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]
    (F : List (Formula ℤ σ)) (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n)
    (x : σ → ZMod (p ^ (greenbergPrecision F * n)))
    (hx : ∀ f ∈ F, PadicInt.toZModPow (greenbergPrecision F * n)
      (valueAt (fun i => ((x i).val : ℤ_[p])) f) = 0) :
    ∃ y : σ → ℤ_[p], (∀ i, PadicInt.toZModPow n (y i) = ((x i).val : ZMod (p^n))) ∧
      ∀ f ∈ F, valueAt y f = 0 := by
  have he : ∀ f ∈ F, (p : ℤ_[p]) ^ (greenbergPrecision F * n) ∣
      valueAt (fun i => ((x i).val : ℤ_[p])) f := by
    intro f hf
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    exact hx f hf
  obtain ⟨y, hy, hz⟩ := (greenbergPrecision_spec F).2 p n hn _ he
  refine ⟨y, ?_, hz⟩
  intro i
  have hi := hy i
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero, map_natCast] at hi
  exact hi

end Q473Plus.Lie.Grid
