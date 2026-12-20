import ExactJoinLie19EffectiveOutput
namespace Q473Plus.Lie
open Q473.Main Q473.Fields Q473.Variety Greenberg Grid.Model

theorem terminal19_greenberg_exists_max {α : Type*} (f : α → ℕ) (i : α) (n b : ℕ)
    (hi : n ≤ f i) (hb : ∀ j, f j ≤ b) :
    ∃ j, n ≤ f j ∧ f j ≤ b ∧ ∀ k, f k ≤ f j := by
  classical
  have hex : ∃ j, f j = Nat.findGreatest (fun m => ∃ j, f j = m) b :=
    by
      let P := fun m => ∃ j, f j = m
      change P (Nat.findGreatest P b)
      apply Nat.findGreatest_spec (hb i)
      exact ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := hex
  have hmax : ∀ k, f k ≤ f j := by
    intro k
    rw [hj]
    exact Nat.le_findGreatest (hb k) ⟨k, rfl⟩
  exact ⟨j, hi.trans (hmax i), hb j, hmax⟩

theorem terminal19_greenberg_maximum {g d : ℕ} (theory : ∀ r, Decomposition r)
    (C : ℕ → ℕ → ℕ) (D h : ℕ)
    (upper : ∀ i : Member g d, Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
      Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤ greenberg_layerBound theory C D g d h)
    (i : Member g d)
    (e : (Fin g → Fin 2 → ZMod (2 ^ (2 ^ h))) ↪
      ↥(i.variety.fieldTorsion (solvableLayer i.K h))) :
    ∃ j : Member g d,
      2 ^ (2*g*2^h) ≤ Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) ∧
      Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) ≤
        2^(greenberg_growthCoefficient theory C D g d * 2^h) ∧
      ∀ k : Member g d, Nat.card ↥(k.variety.fieldTorsion (solvableLayer k.K h)) ≤
        Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) := by
  letI := (upper i).1
  have hc := Nat.card_le_card_of_injective e e.injective
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ZMod.card, ← pow_mul, ← pow_mul] at hc
  apply terminal19_greenberg_exists_max
    (fun j : Member g d => Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h))) i
  · rw [show 2 * g * 2 ^ h = 2 ^ h * (2 * g) by ring]
    exact hc
  · intro j
    exact (upper j).2.trans (greenberg_layerBound_growth theory C D g d h)

end Q473Plus.Lie

