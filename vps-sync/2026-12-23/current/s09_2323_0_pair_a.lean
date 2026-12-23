import Mathlib

namespace Q473.CE74

open Matrix

theorem block_columns_2323 {R O ι κ : Type*} [CommRing R] [CommRing O]
    [Algebra R O] [Fintype ι] [Fintype κ]
    (β : Module.Basis ι R O) (w : κ → O) (ℓ : O) (n : ℕ)
    (f : ι → ι → Matrix κ κ R)
    (upper : ∀ v : ι × κ → R, ∃ c : O, ∀ a : κ,
      ℓ ^ n ∣ (∑ i, β i * algebraMap R O
        (((Matrix.of fun p q : ι × κ => f p.1 q.1 p.2 q.2) *ᵥ v) (i,a))) - c * w a)
    (j : ι) (k : κ) :
    ∃ c : O, ∀ a : κ, ℓ ^ n ∣
      (∑ i, β i * algebraMap R O (f i j a k)) - c * w a := by
  classical
  obtain ⟨c,hc⟩ := upper (fun q => if q = (j,k) then 1 else 0)
  refine ⟨c, fun a => ?_⟩
  simpa [Matrix.mulVec, dotProduct, mul_ite] using hc a

end Q473.CE74
#print axioms Q473.CE74.block_columns_2323
