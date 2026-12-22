import SearchLift19Tests
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Extend19

theorem realizeTables {α B X C Y K Ω : Type} [Field K] [CharZero K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    [DecidableEq B] [DecidableEq X] [DecidableEq C] [DecidableEq Y]
    [Encodable (X → K)] {n r s : ℕ} (e : ℕ ≃ (Fin n → K))
    (occ : α → ℕ → Prop) (a b : α) (d : ℕ)
    (c c' : ℕ → K) (p q : List (EquationCode (B ⊕ X)))
    (p' q' : List (EquationCode (C ⊕ Y)))
    (src : occ a = tableOcc c p q) (dst : occ b = tableOcc c' p' q')
    (charts : (B → K) → (X → K) →
      List (List (MvPolynomial (Fin n) K) × List (MvPolynomial (Fin n) K)))
    (base : C ≃ B ⊕ Fin n) (point : Y ≃ X)
    (dom : Query K (Fin r)) (l : Query K (Fin n ⊕ Fin s))
    (π : Fin s → Fin r) (g child : Query K (Fin n ⊕ Fin r))
    (input : (B → K) → (X → K) → Fin r → Ω) (baseInput : (B → K) → Fin s → Ω)
    (compat : ∀ u x, input u x ∘ π = baseInput u)
    (source : ∀ u x, satisfies (p.map (decodeEquation c)) (q.map (decodeEquation c))
      (Sum.elim u x) → holds id dom (input u x))
    (graph : ∀ u x y, holds id g (Sum.elim y (input u x)) ↔ chartGraph (charts u x) y)
    (target : ∀ u x z, holds id child (Sum.elim (algebraMap K Ω ∘ z) (input u x)) →
      satisfies (p'.map (decodeEquation c')) (q'.map (decodeEquation c'))
        (Sum.elim (Sum.elim u z ∘ base) (x ∘ point)))
    (ok : ∀ j ∈ liftTests d dom l π g child, holds id j (Empty.elim : Empty → Ω)) :
    Branches19Tables occ a d b := by
  obtain ⟨hd,ht⟩ := liftTests_sound d dom l π g child ok
  refine .checked e c c' p q p' q' src dst
    (fun u y => holds id l (Sum.elim y (baseInput u))) charts base point
    (fun u => hd (baseInput u)) ?_
  intro u x hx
  obtain ⟨hu,hv⟩ := ht (input u x) (source u x hx)
  refine ⟨?_,?_,?_⟩
  · obtain ⟨y,hy,he⟩ := hu
    exact ⟨y,(graph u x y).mp hy,fun z hz => he z ((graph u x z).mpr hz)⟩
  · intro y hy
    have h := (hv y ((graph u x y).mpr hy)).1
    rw [compat u x] at h
    exact h
  · intro z hz
    exact target u x z (hv _ ((graph u x _).mpr hz)).2

#print axioms realizeTables
end Q473Plus.Effect.FiniteProof.Lift19
