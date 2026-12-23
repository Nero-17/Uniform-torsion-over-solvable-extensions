import Mathlib

namespace Q473.CE74.FieldTrace1192

inductive Expr where
  | input (i : ℕ)
  | const (z : ℤ)
  | add (x y : Expr)
  | mul (x y : Expr)
  | neg (x : Expr)
  | inv (x : Expr)

variable {K : Type*} [Field K]

def eval (v : ℕ → K) : Expr → K
  | .input i => v i
  | .const z => z
  | .add x y => eval v x + eval v y
  | .mul x y => eval v x * eval v y
  | .neg x => -eval v x
  | .inv x => (eval v x)⁻¹

inductive Op where
  | add (x y : Expr)
  | mul (x y : Expr)
  | neg (x : Expr)
  | zero (x : Expr)
  | nonzeroInv (x : Expr)

def output : Op → Expr
  | .add x y => .add x y
  | .mul x y => .mul x y
  | .neg x => .neg x
  | .zero x => x
  | .nonzeroInv x => .inv x

def guardAt (v : ℕ → K) : Op → Prop
  | .zero x => eval v x = 0
  | .nonzeroInv x => eval v x ≠ 0
  | _ => True

def correct (v : ℕ → K) (a : K) : Op → Prop
  | .add x y => a = eval v x + eval v y
  | .mul x y => a = eval v x * eval v y
  | .neg x => a = -eval v x
  | .zero x => eval v x = 0 ∧ a = 0
  | .nonzeroInv x => eval v x ≠ 0 ∧ a * eval v x = 1

theorem specialize (v : ℕ → K) (o : Op) (h : guardAt v o) :
    correct v (eval v (output o)) o := by
  cases o with
  | add x y => rfl
  | mul x y => rfl
  | neg x => rfl
  | zero x => exact ⟨h, h⟩
  | nonzeroInv x => exact ⟨h, inv_mul_cancel₀ (show eval v x ≠ 0 from h)⟩

variable {S : Type*} (v : ℕ → K) (edge : S → Op → S → Prop)

def step (t s : S) : Prop :=
  ∃ o, edge s o t ∧ correct v (eval v (output o)) o

inductive Record : S → List Op → S → Prop where
  | nil (s) : Record s [] s
  | cons {s t u o os} : edge s o t → guardAt v o →
      Record t os u → Record s (o :: os) u

theorem replay {s u : S} {os : List Op} (h : Record v edge s os u) :
    Relation.ReflTransGen (fun a b => step v edge b a) s u ∧
      ∀ o ∈ os, correct v (eval v (output o)) o := by
  induction h with
  | nil => exact ⟨.refl, by simp⟩
  | @cons s t u o os e g _ ih =>
    refine ⟨Relation.ReflTransGen.head (show step v edge t s from
      ⟨o, e, specialize v o g⟩) ih.1, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact specialize v _ g
    · exact ih.2 p hp

theorem stops {s : S} (terminates : Acc (step v edge) s) :
    ¬ ∃ (path : ℕ → S) (ops : ℕ → Op), path 0 = s ∧
      ∀ n, edge (path n) (ops n) (path (n+1)) ∧ guardAt v (ops n) := by
  induction terminates with
  | intro s _ ih =>
    rintro ⟨path, ops, rfl, h⟩
    exact ih (path 1) ⟨ops 0, (h 0).1, specialize v _ (h 0).2⟩
      ⟨fun n => path (n+1), fun n => ops (n+1), rfl, fun n => h (n+1)⟩

end Q473.CE74.FieldTrace1192
