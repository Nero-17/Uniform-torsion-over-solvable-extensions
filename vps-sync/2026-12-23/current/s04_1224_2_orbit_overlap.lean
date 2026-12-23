import Mathlib

namespace Q473Plus.S04.Orbit1224

variable {K V T : Type*} [Field K] [AddCommGroup V] [Module K V]

def related (P Q : T → Projectivization K V) : Prop :=
  ∃ A : V ≃ₗ[K] V, ∀ t (v : V) (hv : v ≠ 0),
    Projectivization.mk K v hv = P t →
    Projectivization.mk K (A v) (by simpa using hv) = Q t

theorem chain {P Q R : T → Projectivization K V}
    (h : related P Q) (k : related Q R) : related P R := by
  obtain ⟨A, ha⟩ := h
  obtain ⟨B, hb⟩ := k
  refine ⟨A.trans B, ?_⟩
  intro t v hv he
  exact hb t (A v) (by simpa using hv) (ha t v hv he)

theorem overlap [FiniteDimensional K V] {X I : Type*} [TopologicalSpace X] [Fintype I]
    (U : I → Set X) (_ho : ∀ i, IsOpen (U i))
    (P : ∀ i, U i → T → Projectivization K V)
    (transition : ∀ x i j (hi : x ∈ U i) (hj : x ∈ U j),
      related (P i ⟨x, hi⟩) (P j ⟨x, hj⟩))
    (S : T → Projectivization K V) (c : X → I) (hc : ∀ x, x ∈ U (c x)) :
    (∀ x i j (hi : x ∈ U i) (hj : x ∈ U j),
      related S (P i ⟨x, hi⟩) ↔ related S (P j ⟨x, hj⟩)) ∧
    (let A : Set X := {x | ∃ i, ∃ hi : x ∈ U i, related S (P i ⟨x, hi⟩)}
     let B : Set X := {x | related S (P (c x) ⟨x, hc x⟩)}
     A = B ∧ ((∃ x ∈ A, ∃ y ∈ A, x ≠ y) ↔ (∃ x ∈ B, ∃ y ∈ B, x ≠ y))) := by
  constructor
  · intro x i j hi hj
    exact ⟨fun h => chain h (transition x i j hi hj),
      fun h => chain h (transition x j i hj hi)⟩
  · intro A B
    have he : A = B := by
      ext x
      constructor
      · rintro ⟨i, hi, h⟩
        exact chain h (transition x i (c x) hi (hc x))
      · intro h
        exact ⟨c x, hc x, h⟩
    exact ⟨he, by rw [he]⟩

end Q473Plus.S04.Orbit1224
