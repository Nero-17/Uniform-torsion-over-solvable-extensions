import ExactJoinTerminal19GreenbergMaximum
import Q473Plus.Primary
import Mathlib

namespace Q473Plus.Lie.Transport184
open Q473.Main Q473.Fields Q473.Variety Greenberg Grid.Model Submodule

variable {g d : ℕ}

abbrev Layer (i : Member g d) (h : ℕ) :=
  ↥(i.variety.fieldTorsion (solvableLayer i.K h))

abbrev Part (i : Member g d) (h p : ℕ) :=
  {x : Layer i h // ∃ k : ℕ, (p ^ k) • x = 0}

abbrev primes (P : ℕ) := (Finset.range (P+1)).filter Nat.Prime

theorem component_transport (i : Member g d) (h P : ℕ) (e : ℕ → ℕ)
    (data : ∀ p ∈ primes P,
      (∀ x : ↥(primaryPart (Layer i h) p), (p ^ e p) • x = 0) ∧
      Nonempty (torsionBy ℤ (Layer i h) ((p : ℤ) ^ e p) ↪ Fin (p ^ (2*g*e p)))) :
    ∀ p : ↥(primes P), Nonempty (Part i h p.val ↪
      (Fin (2*g) → ZMod (p.val ^ e p.val))) := by
  classical
  rintro ⟨p, hp⟩
  obtain ⟨kill, ⟨number⟩⟩ := data p hp
  have prime : p.Prime := (Finset.mem_filter.mp hp).2
  letI : NeZero (p ^ e p) := ⟨pow_ne_zero _ prime.ne_zero⟩
  have mem (x : Part i h p) : x.val ∈ torsionBy ℤ (Layer i h) ((p : ℤ) ^ e p) := by
    let y : ↥(primaryPart (Layer i h) p) := ⟨x.val, x.property⟩
    have hy : (p ^ e p) • x.val = 0 := congrArg Subtype.val (kill y)
    change ((p : ℤ) ^ e p) • x.val = 0
    rw [← Nat.cast_pow, natCast_zsmul]
    exact hy
  let into : Part i h p ↪ torsionBy ℤ (Layer i h) ((p : ℤ) ^ e p) :=
    ⟨fun x => ⟨x.val, mem x⟩, by
      intro x y eq
      have hval := congrArg (fun z : ↥(torsionBy ℤ (Layer i h) ((p : ℤ) ^ e p)) => z.val) eq
      exact Subtype.ext hval⟩
  have card : Fintype.card (Fin (p ^ (2*g*e p))) =
      Fintype.card (Fin (2*g) → ZMod (p ^ e p)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
      ← pow_mul, Nat.mul_comm (e p)]
  exact ⟨(into.trans number).trans (Fintype.equivOfCardEq card).toEmbedding⟩

theorem components184 (theory : ∀ r, Decomposition r) (C : ℕ → ℕ → ℕ) (D : ℕ)
    (h : ℕ) (i : Member g d) :
    let P := primeCutoff C D g d
    let e := Grid.Model.greenbergPrimaryExponent theory C D g d h
    (∀ p ∈ primes P,
      (∀ x : ↥(primaryPart (Layer i h) p), (p ^ e p) • x = 0) ∧
      Nonempty (torsionBy ℤ (Layer i h) ((p : ℤ) ^ e p) ↪ Fin (p ^ (2*g*e p)))) →
    ∀ p : ↥(primes P), Nonempty (Part i h p.val ↪
      (Fin (2*g) → ZMod (p.val ^ e p.val))) := by
  intro P e
  exact component_transport i h P e

#print axioms components184
end Q473Plus.Lie.Transport184
