import SearchLift19Realize
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Extend19 Leaf19
variable {K Ω X B C Y T V : Type} [Field K] [Field Ω] [Algebra K Ω]
    {r n s : ℕ}

def rowsAt (c : ℕ → K) (p q : List (EquationCode T)) (j : T → V) : Query K V :=
  rename j (.both (equations (0 : K) 1 c p) (opensList c q))

theorem rowsAt_spec (c : ℕ → K) (p q : List (EquationCode T)) (j : T → V)
    (w : V → Ω) (x : T → K) (he : w ∘ j = algebraMap K Ω ∘ x) :
    holds id (rowsAt c p q j) w ↔
      satisfies (p.map (decodeEquation c)) (q.map (decodeEquation c)) x := by
  rw [rowsAt,holds_rename,he,holds,equations_spec (0 : K) 1 c id rfl rfl,opensList_spec]
  simp only [satisfies, sample_eval, Function.id_comp, ne_eq,
    map_eq_zero_iff _ (algebraMap K Ω).injective]

def sourceInput (e : B ⊕ X ≃ Fin r) (u : B → K) (x : X → K) : Fin r → Ω :=
  algebraMap K Ω ∘ Sum.elim u x ∘ e.symm

def targetIndex (e : B ⊕ X ≃ Fin r) (base : C ≃ B ⊕ Fin n) (point : Y ≃ X) :
    C ⊕ Y → Fin n ⊕ Fin r :=
  Sum.elim (fun c => Sum.elim (fun b => Sum.inr (e (.inl b))) Sum.inl (base c))
    (fun y => Sum.inr (e (.inr (point y))))

theorem sourceInput_project (e : B ⊕ X ≃ Fin r) (b : Fin s → B) (u : B → K) (x : X → K) :
    (sourceInput e u x : Fin r → Ω) ∘ (fun i => e (.inl (b i))) =
      algebraMap K Ω ∘ u ∘ b := by
  funext i
  simp [sourceInput]

theorem sourceInput_eq (e : B ⊕ X ≃ Fin r) (u : B → K) (x : X → K) :
    (sourceInput e u x : Fin r → Ω) ∘ e = algebraMap K Ω ∘ Sum.elim u x := by
  funext i
  simp [sourceInput]

theorem targetIndex_eq (e : B ⊕ X ≃ Fin r) (base : C ≃ B ⊕ Fin n) (point : Y ≃ X)
    (u : B → K) (x : X → K) (z : Fin n → K) :
    Sum.elim (algebraMap K Ω ∘ z) (sourceInput e u x) ∘ targetIndex e base point =
      algebraMap K Ω ∘ Sum.elim (Sum.elim u z ∘ base) (x ∘ point) := by
  funext i
  cases i with
  | inl c => cases h : base c <;> simp [targetIndex,sourceInput,h]
  | inr y => simp [targetIndex,sourceInput]

#print axioms rowsAt_spec
#print axioms targetIndex_eq
end Q473Plus.Effect.FiniteProof.Lift19
