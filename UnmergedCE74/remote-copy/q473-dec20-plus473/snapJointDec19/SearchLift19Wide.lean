import SearchLift19Tables
import SearchRootBatchCount

namespace Q473Plus.Effect.FiniteProof
open Degree SearchProgramRoot Extend19 Payload.GeometricFamily Lift19

def branches19Check {α : Type} [DecidableEq α]
    (read : α → ℕ → Option (ℕ × α)) (a : α)
    (u : Instruction (ℕ ⊕ α)) (t : ℕ) : Bool :=
  match read a t, u with
  | some (d,b), .branches d' b' => decide (d' = d ∧ b' = .inr b)
  | _, _ => false

theorem branches19Check_pass {α : Type} [DecidableEq α]
    (read : α → ℕ → Option (ℕ × α)) (a : α) (t d : ℕ) (b : α)
    (h : read a t = some (d,b)) :
    branches19Check read a (.branches d (.inr b)) t = true := by
  simp [branches19Check,h]

def lift19Point {X Y K : Type} (e : Y ≃ X) : (X → K) ↪ (Y → K) where
  toFun x := x ∘ e
  inj' := by
    intro x z h
    funext a
    change x ∘ e = z ∘ e at h
    simpa using congrFun h (e.symm a)

inductive Branches19Tables {α : Type} (occ : α → ℕ → Prop) (a : α) (d : ℕ) (b : α) : Prop
  | checked {B X C Y K Ω : Type} [Field K] [CharZero K]
      [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
      [DecidableEq B] [DecidableEq X] [DecidableEq C] [DecidableEq Y]
      [Encodable (X → K)] {n : ℕ} (e : ℕ ≃ (Fin n → K))
      (c c' : ℕ → K) (p q : List (EquationCode (B ⊕ X)))
      (p' q' : List (EquationCode (C ⊕ Y)))
      (src : occ a = tableOcc c p q) (dst : occ b = tableOcc c' p' q')
      (L : (B → K) → (Fin n → Ω) → Prop)
      (charts : (B → K) → (X → K) →
        List (List (MvPolynomial (Fin n) K) × List (MvPolynomial (Fin n) K)))
      (base : C ≃ B ⊕ Fin n) (point : Y ≃ X)
      (degree : ∀ u, ¬ ∃ f : Fin (d+1) → (Fin n → Ω), Function.Injective f ∧ ∀ i, L u (f i))
      (tests : ∀ u x, satisfies (p.map (decodeEquation c)) (q.map (decodeEquation c))
        (Sum.elim u x) →
        (∃! y : Fin n → Ω, Lift19.chartGraph (charts u x) y) ∧
        (∀ y, Lift19.chartGraph (charts u x) y → L u y) ∧
        (∀ z, Lift19.chartGraph (charts u x) (algebraMap K Ω ∘ z) →
          satisfies (p'.map (decodeEquation c')) (q'.map (decodeEquation c'))
            (Sum.elim (Sum.elim u z ∘ base) (x ∘ point))))

theorem branches19Sample {α : Type} {occ : α → ℕ → Prop} {a b : α} {d : ℕ}
    (w : Branches19Tables occ a d b) (m : ℕ) (hm : occ a m) :
    sampleCheck occ m (.branches d b) := by
  cases w with
  | checked e c c' p q p' q' src dst L charts base point degree tests =>
    exact tables_sample e occ a b d c c' p q p' q' src dst L charts
      (fun u z => Sum.elim u z ∘ base) (fun _ _ => lift19Point point) degree tests m hm

variable {K I α : Type} [Field K] [CharZero K] [Encodable I]
    {J : I → Type} [∀ i, Finite (J i)]
    (E : ∀ i, List (MvPolynomial (J i) K)) (D : ℕ) (occ : α → ℕ → Prop)

theorem branches19WideSafe [DecidableEq α]
    (read : α → ℕ → Option (ℕ × α))
    (realize : ∀ a t d b, read a t = some (d,b) → Branches19Tables occ a d b)
    (a : α) (u : Instruction (ℕ ⊕ α)) (t : ℕ)
    (h : branches19Check read a u t = true) (m : ℕ) (hm : occ a m) :
    sampleCheck (nativeRootOccurs E D occ) m u := by
  cases hr : read a t with
  | none => simp [branches19Check,hr] at h
  | some p =>
    obtain ⟨d,b⟩ := p
    cases u <;> simp only [branches19Check,hr,Bool.false_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact branches19Sample (realize a t _ _ hr) m hm

#print axioms branches19WideSafe
end Q473Plus.Effect.FiniteProof
