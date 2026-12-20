import SearchLift19Equations
import CommonCodeExtend

namespace Q473Plus.Effect.FiniteProof.Lift19
open Extend19

def tableOcc {B X K : Type} [Field K] [DecidableEq B] [DecidableEq X]
    (c : ℕ → K) (p q : List (EquationCode (B ⊕ X))) (m : ℕ) : Prop :=
  ∃ (u : B → K) (s : Finset (X → K)), m = s.card ∧
    ∀ x ∈ s, satisfies (p.map (decodeEquation c)) (q.map (decodeEquation c)) (Sum.elim u x)

theorem tables_sample {α B X C Y K Ω : Type} [Field K] [CharZero K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    [DecidableEq B] [DecidableEq X] [DecidableEq C] [DecidableEq Y]
    [Encodable (X → K)] {n : ℕ} (e : ℕ ≃ (Fin n → K))
    (occ : α → ℕ → Prop) (a b : α) (D : ℕ)
    (c c' : ℕ → K) (p q : List (EquationCode (B ⊕ X)))
    (p' q' : List (EquationCode (C ⊕ Y)))
    (src : occ a = tableOcc c p q) (dst : occ b = tableOcc c' p' q')
    (L : (B → K) → (Fin n → Ω) → Prop)
    (charts : (B → K) → (X → K) →
      List (List (MvPolynomial (Fin n) K) × List (MvPolynomial (Fin n) K)))
    (base : (B → K) → (Fin n → K) → C → K)
    (point : (B → K) → (Fin n → K) → ((X → K) ↪ (Y → K)))
    (degree : ∀ u, ¬ ∃ f : Fin (D+1) → (Fin n → Ω), Function.Injective f ∧ ∀ i, L u (f i))
    (tests : ∀ u x, satisfies (p.map (decodeEquation c)) (q.map (decodeEquation c))
      (Sum.elim u x) →
      (∃! y : Fin n → Ω, chartGraph (charts u x) y) ∧
      (∀ y, chartGraph (charts u x) y → L u y) ∧
      (∀ z, chartGraph (charts u x) (algebraMap K Ω ∘ z) →
        satisfies (p'.map (decodeEquation c')) (q'.map (decodeEquation c'))
          (Sum.elim (base u z) (point u z x))))
    (m : ℕ) (hm : occ a m) : sampleCheck occ m (.branches D b) := by
  classical
  rw [src] at hm
  obtain ⟨u,s,rfl,hs⟩ := hm
  let code := (Encodable.encode : (X → K) → ℕ)
  let d := Function.invFun code
  have hd : Function.LeftInverse d code :=
    Function.leftInverse_invFun Encodable.encode_injective
  let t := s.image code
  have hmem (i : ℕ) (hi : i ∈ t) : d i ∈ s := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    rwa [hd x]
  have hinj : Set.InjOn d ↑t := by
    intro i hi j hj he
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hj
    rw [hd x,hd y] at he
    exact congrArg code he
  have ht (i : ℕ) (hi : i ∈ t) := tests u (d i) (hs _ (hmem i hi))
  have hcard : t.card = s.card := Finset.card_image_of_injective _ Encodable.encode_injective
  rw [← hcard]
  refine chart_sample occ b t D (L u) (fun i => charts u (d i))
    (fun z i => satisfies (p'.map (decodeEquation c')) (q'.map (decodeEquation c'))
      (Sum.elim (base u (e z)) (point u (e z) (d i)))) e (degree u) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,hi,h⟩
    exact h (ht i hi).1.exists
  · rintro ⟨i,hi,y,z,hy,hz,hne⟩
    exact hne ((ht i hi).1.unique hy hz)
  · exact fun i hi => (ht i hi).2.1
  · exact fun i hi z => (ht i hi).2.2 (e z)
  · intro z _ v hv hchild
    rw [dst]
    refine ⟨base u (e z),v.image (fun i => point u (e z) (d i)),?_,?_⟩
    · symm
      apply Finset.card_image_of_injOn
      intro i hi j hj he
      exact hinj (hv hi) (hv hj) ((point u (e z)).injective he)
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      exact hchild i hi

#print axioms tables_sample
end Q473Plus.Effect.FiniteProof.Lift19
