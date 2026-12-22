import CommonNegative

namespace Q473Plus.Effect.Payload

section
variable {k S Ω J : Type} [Field k] [Field S] [Field Ω] [Algebra k S] [Algebra k Ω]

theorem chart_local_ne_zero (A : J → Subalgebra k S) (i : J)
    (v : A i →ₐ[k] Ω) (a : ∀ j, A j) (hne : v (a i) ≠ 0) : a i ≠ 0 := by
  intro h
  apply hne
  rw [h, map_zero]

theorem tuple_local_ne_zero (A : J → Subalgebra k S) (i : J)
    (v : A i →ₐ[k] Ω) (s : S) (a : ∀ j, A j) (hne : v (a i) ≠ 0) :
    (s, a) ≠ 0 := by
  intro h
  exact chart_local_ne_zero A i v a hne (congrArg (fun p : S × (∀ j, A j) => p.2 i) h)

end

open AlgebraicGeometry

theorem open_section_ne_zero_of_value {X : Scheme.{0}} {Ω : Type} [Field Ω]
    (U : X.Opens) (v : Γ(X, U) →+* Ω) (a : Γ(X, U)) (hne : v a ≠ 0) :
    a ≠ 0 := by
  intro h
  apply hne
  rw [h, map_zero]

#print axioms tuple_local_ne_zero
#print axioms open_section_ne_zero_of_value
end Q473Plus.Effect.Payload
