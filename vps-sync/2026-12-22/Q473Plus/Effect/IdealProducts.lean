import Mathlib
namespace Q473Plus.Effect.Atlas.Query
open scoped Pointwise
theorem ideal_power_products {R : Type*} [CommRing R] {m : ℕ} (g : Fin m → R) (n : ℕ) :
    (Ideal.span (Set.range g)) ^ n =
      Ideal.span (Set.range (fun t : Fin n → Fin m => ∏ i, g (t i))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, Ideal.span_mul_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_,⟨j,rfl⟩,_,⟨w,rfl⟩,rfl⟩
      exact ⟨Fin.cons j w,by simp [Fin.prod_univ_succ]⟩
    · rintro ⟨w,rfl⟩
      exact ⟨_,⟨w 0,rfl⟩,_,⟨fun i => w i.succ,rfl⟩,(Fin.prod_univ_succ (fun i => g (w i))).symm⟩
end Q473Plus.Effect.Atlas.Query
