import ExactJoinTerminal19GreenbergMaximum

namespace Q473Plus.Lie.D1Upper
open Q473.Main Q473.Fields Q473.Variety Greenberg Grid.Model

variable {g d : ℕ} (theory : ∀ r, Decomposition r) (C : ℕ → ℕ → ℕ) (D : ℕ)

abbrev Layer (i : Member g d) (h : ℕ) :=
  ↥(i.variety.fieldTorsion (solvableLayer i.K h))

def primes (P : ℕ) := (Finset.range (P+1)).filter Nat.Prime

def Support (i : Member g d) (h P : ℕ) : Prop :=
  ∀ x : Layer i h, ∀ p : ℕ, p.Prime → p ∣ addOrderOf x → p ≤ P

abbrev Part (i : Member g d) (h p : ℕ) :=
  {x : Layer i h // ∃ k : ℕ, (p ^ k) • x = 0}

def Components (i : Member g d) (h P : ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ p : ↥(primes P), Nonempty (Part i h p.val ↪
    (Fin (2*g) → ZMod (p.val ^ e p.val)))

def Upper (g d h : ℕ) : Prop :=
  ∀ i : Member g d, Finite (Layer i h) ∧
    Nat.card (Layer i h) ≤ greenberg_layerBound theory C D g d h

variable
  (support : ∀ h (i : Member g d), Support i h (primeCutoff C D g d))
  (components : ∀ h (i : Member g d), Components i h (primeCutoff C D g d)
    (Grid.Model.greenbergPrimaryExponent theory C D g d h))
  (pairA : ∀ h (i : Member g d) (P : ℕ), Support i h P →
    Nonempty (Layer i h ↪ ((p : ↥(primes P)) → Part i h p.val)))
  (pairB : ∀ h (i : Member g d) (P : ℕ) (e : ℕ → ℕ),
    Components i h P e → (Layer i h ↪ ((p : ↥(primes P)) → Part i h p.val)) →
    Finite (Layer i h) ∧ Nat.card (Layer i h) ≤ torsionBound g P e)

include support components pairA pairB

theorem upper_projection (h : ℕ) :
    (∀ i : Member g d, Support i h (primeCutoff C D g d)) ∧
    Upper theory C D g d h := by
  refine ⟨support h, ?_⟩
  intro i
  obtain ⟨f⟩ := pairA h i _ (support h i)
  exact pairB h i _ _ (components h i) f

theorem compose_d1_upper (i : Member g d)
    (lower : ∀ h : ℕ, (Fin g → Fin 2 → ZMod (2 ^ (2 ^ h))) ↪ Layer i h)
    (h : ℕ) :
    ((∀ j : Member g d, Support j h (primeCutoff C D g d)) ∧
      Upper theory C D g d h) ∧
    ∃ j : Member g d, 2 ^ (2*g*2^h) ≤ Nat.card (Layer j h) ∧
      Nat.card (Layer j h) ≤ 2^(greenberg_growthCoefficient theory C D g d * 2^h) ∧
      ∀ k : Member g d, Nat.card (Layer k h) ≤ Nat.card (Layer j h) := by
  have u := upper_projection theory C D support components pairA pairB h
  exact ⟨u, terminal19_greenberg_maximum theory C D h u.2 i (lower h)⟩

end Q473Plus.Lie.D1Upper
