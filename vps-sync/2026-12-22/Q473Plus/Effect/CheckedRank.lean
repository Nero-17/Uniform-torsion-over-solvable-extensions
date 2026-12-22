import Q473Plus.Effect.GeometricFamily
namespace Q473Plus.Effect
open CategoryTheory AlgebraicGeometry
variable {α : Type*} (dim : α → ℕ × ℕ)
inductive Candidate (α : Type*) where
| terminal (d : ℕ)
| projection (n : ℕ) (b : α) (f : Fin n → α)
namespace Candidate

def drops (a b : α) : Bool :=
  decide ((dim b).1 < (dim a).1 ∨ ((dim b).1 = (dim a).1 ∧ (dim b).2 < (dim a).2))

theorem drop_ok {a b : α} (h : drops dim a b = true) : Prod.Lex (· < ·) (· < ·) (dim b) (dim a) := by
  unfold drops at h
  rw [decide_eq_true_eq] at h
  cases hb : dim b with
  | mk x y =>
    cases ha : dim a with
    | mk u v =>
      rw [hb, ha] at h
      rcases h with h | ⟨e,h⟩
      · exact Prod.Lex.left _ _ h
      · change x = u at e
        subst x
        exact Prod.Lex.right _ h

def decreases (a : α) : Candidate α → Bool
  | .terminal _ => true
  | .projection n b f => drops dim a b && decide (∀ i : Fin n, drops dim a (f i) = true)

def compile (a : α) (s : Candidate α) (ok : decreases dim a s = true) : Strata (Smaller dim a) :=
  match s with
  | .terminal d => .finite d
  | .projection n b f =>
    have h := Bool.and_eq_true_iff.mp ok
    let base : Smaller dim a := ⟨b, drop_ok dim h.1⟩
    .power n base (fun i => if hi : i < n then
      ⟨f ⟨i,hi⟩,drop_ok dim (of_decide_eq_true h.2 ⟨i,hi⟩)⟩ else base)

variable (read : α → ℕ → Candidate α) (verify : α → ℕ → Bool)
def accepts (a : α) (i : ℕ) := verify a i && decreases dim a (read a i)
variable (existsCode : ∀ a, ∃ i, accepts dim read verify a i = true)
def searched (a : α) : Strata (Smaller dim a) :=
  let hit := scan (accepts dim read verify a) (existsCode a) 0 (Nat.zero_le _)
  compile dim a (read a hit.val) (Bool.and_eq_true_iff.mp hit.property.1).2

theorem searched_sound (occurs : α → ℕ → Prop)
    (sound : ∀ a i, verify a i = true → ∀ h k, occurs a k →
      Represents (fun c : Smaller dim a => occurs c.val) (compile dim a (read a i) h) k)
    (a : α) (k : ℕ) (hk : occurs a k) :
    Represents (fun c : Smaller dim a => occurs c.val) (searched dim read verify existsCode a) k := by
  let hit := scan (accepts dim read verify a) (existsCode a) 0 (Nat.zero_le _)
  exact sound a hit.val (Bool.and_eq_true_iff.mp hit.property.1).1 _ k hk
end Candidate
end Q473Plus.Effect

