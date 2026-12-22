import Q473Plus.Effect.AffineZeroTest
namespace Q473Plus.Effect
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {n : ℕ}

def unitCode [DecidableEq R] (enum : ℕ → R) (w : Fin n → R) (k : ℕ) : Bool :=
  let u := (Encodable.decode (α := Fin n → ℕ) k).getD 0
  decide ((∑ i, enum (u i) * w i) = 1)

theorem unitCode_spec [DecidableEq R] (enum : ℕ → R) (onto : Function.Surjective enum)
    (w : Fin n → R) :
    (∃ k, unitCode enum w k = true) ↔ ¬ ∃ f : R →ₐ[K] Ω, ∀ j, f (w j) = 0 := by
  rw [affine_zero_test Ω,Ideal.eq_top_iff_one,Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨k,h⟩
    unfold unitCode at h
    exact ⟨_,of_decide_eq_true h⟩
  · rintro ⟨c,hc⟩
    choose u hu using fun i => onto (c i)
    refine ⟨Encodable.encode u,?_⟩
    simp only [unitCode,Encodable.encodek,Option.getD_some,decide_eq_true_eq,hu,hc]
end Q473Plus.Effect
