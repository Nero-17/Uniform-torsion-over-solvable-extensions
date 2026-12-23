import Mathlib

namespace Q473.CE74.Marked1205A

def graph {A P : Type*} [Add A] (j : A → P) (x y z : P) : Prop :=
  ∃ a b, j a = x ∧ j b = y ∧ j (a + b) = z

/-- The bundle comparison is for the canonical polarization bundle.
No choice of a theta divisor occurs in the transport. -/
theorem transport {A B P Q I : Type*} [AddGroup A] [AddGroup B]
    (j : A → P) (k : B → Q) (m : I → A) (n : I → B)
    (polarized bundleIso : (A ≃+ B) → Prop)
    (projective : (P ≃ Q) → Prop)
    (poincare : ∀ f, polarized f → bundleIso f)
    (completeSystem : ∀ f, bundleIso f →
      ∃ T : P ≃ Q, projective T ∧ ∀ a, T (j a) = k (f a))
    (f : A ≃+ B) (hf : polarized f) (hm : ∀ i, f (m i) = n i) :
    ∃ T : P ≃ Q, projective T ∧
      (∀ x, x ∈ Set.range j ↔ T x ∈ Set.range k) ∧
      T (j 0) = k 0 ∧ (∀ i, T (j (m i)) = k (n i)) ∧
      ∀ x y z, graph j x y z ↔ graph k (T x) (T y) (T z) := by
  obtain ⟨T, hp, ht⟩ := completeSystem f (poincare f hf)
  refine ⟨T, hp, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨f a, (ht a).symm⟩
    · rintro ⟨b, hb⟩
      obtain ⟨a, rfl⟩ := f.surjective b
      exact ⟨a, T.injective ((ht a).trans hb)⟩
  · rw [ht, map_zero]
  · intro i
    rw [ht, hm]
  · intro x y z
    constructor
    · rintro ⟨a, b, rfl, rfl, rfl⟩
      refine ⟨f a, f b, (ht a).symm, (ht b).symm, ?_⟩
      rw [ht, map_add]
    · rintro ⟨u, v, hx, hy, hz⟩
      obtain ⟨a, rfl⟩ := f.surjective u
      obtain ⟨b, rfl⟩ := f.surjective v
      refine ⟨a, b, T.injective ((ht a).trans hx),
        T.injective ((ht b).trans hy), T.injective ?_⟩
      rw [ht, map_add]
      exact hz

end Q473.CE74.Marked1205A
