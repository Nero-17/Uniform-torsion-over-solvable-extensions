import SearchLift19Graph

namespace Q473Plus.Effect.FiniteProof.Lift19.RuleFive1021

def firstChart {n : ℕ} {L : Type} [Field L] (p : Fin n → L) :=
  ∃ i, p i = 1 ∧ ∀ j < i, p j = 0

theorem chart_unique {n : ℕ} {L : Type} [Field L] {p q : Fin n → L}
    (hp : firstChart p) (hq : firstChart q)
    (cross : ∀ i j, p i * q j = p j * q i) : p = q := by
  obtain ⟨i,hi,hpi⟩ := hp
  obtain ⟨j,hj,hqj⟩ := hq
  have e : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · have t := cross i j
      simp [hi,hj,hqj i h] at t
    · exact h
    · have t := cross i j
      simp [hi,hj,hpi j h] at t
  subst j
  funext k
  simpa [hi,hj] using cross k i

theorem terminal {n : ℕ} {L X Z I : Type} [Field L]
    (G : X → (Fin n → L) → Prop) (target returned : Set (Fin n → L))
    (j : Z → Fin n → L) (hj : Function.Injective j)
    (act : I → (Fin n → L) → Fin n → L)
    (fixed : ∀ y, (∀ i, act i y = y) → y ∈ Set.range j)
    (stable : ∀ x y i, G x y → G x (act i y))
    (total : ¬ ∃ x, ¬ ∃ y, G x y)
    (valid : ∀ x y, G x y → firstChart y ∧ y ∈ target ∧ y ∉ returned)
    (projective : ∀ x p q, G x p → G x q → ∀ i k, p i * q k = p k * q i) :
    ∃ f : X → {z // j z ∈ target ∧ j z ∉ returned},
      ∀ x, G x (j (f x).val) ∧ ∀ z, G x (j z) ↔ z = (f x).val := by
  apply rational_assignment (fun y => y ∈ target ∧ y ∉ returned) G
    (fun z x => G x (j z)) j hj act fixed stable total
  · rintro ⟨x,p,q,hp,hq,ne⟩
    exact ne (chart_unique (valid x p hp).1 (valid x q hq).1 (projective x p q hp hq))
  · exact fun x y h => (valid x y h).2
  · exact fun _ _ h => h

#print axioms terminal
end Q473Plus.Effect.FiniteProof.Lift19.RuleFive1021