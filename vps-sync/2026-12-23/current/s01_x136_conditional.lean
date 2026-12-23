import Mathlib

open Filter
namespace Q473.X136

def Recurs {I : Type*} (e : I → ℕ → ℚ) (s : I → ℚ) (q n : ℕ) : Prop :=
  ∀ i h, n ≤ h → e i (h + q) - e i h = ((2 : ℚ)^q - 1) * s i * 2^h

def Period {I : Type*} (e : I → ℕ → ℚ) (s : I → ℚ) (q : ℕ) : Prop :=
  0 < q ∧ ∃ n, Recurs e s q n

-- X ranges over towers at fixed g,d. The finite cover is the input
-- conditional on weak Bombieri–Lang. I indexes pairs (prime, position).
theorem uniform {X R I L : Type*} [Fintype R]
    (layer : X → ℕ → L) (iso : L → L → Prop)
    (ordered : L → I → ℚ)
    (invariant : ∀ a b, iso a b → ordered a = ordered b)
    (rep : R → X) (cover : ∀ x, ∃ r, ∀ h, iso (layer x h) (layer (rep r) h))
    (s : X → I → ℚ)
    (limit : ∀ x i, Tendsto (fun h : ℕ => ordered (layer x h) i / 2^h)
      atTop (nhds (s x i)))
    (support : R → Finset I)
    (outside : ∀ r i, i ∉ support r → s (rep r) i = 0)
    (periodic : ∀ r, ∃ q, Period (fun i h => ordered (layer (rep r) h) i)
      (s (rep r)) q) :
    ∃ B : ℕ, ∀ x, ∃ q n : ℕ, q ≤ B ∧ n ≤ B ∧ 0 < q ∧
      Recurs (fun i h => ordered (layer x h) i) (s x) q n ∧
      (∀ p, Period (fun i h => ordered (layer x h) i) (s x) p → q ≤ p) ∧
      ∀ i, (s x i).den ≤ B := by
  classical
  let e := fun x i h => ordered (layer x h) i
  let q := fun r => Nat.find (periodic r)
  have good (r : R) : Period (e (rep r)) (s (rep r)) (q r) :=
    Nat.find_spec (periodic r)
  choose n hn using fun r => (good r).2
  let D := fun r => (support r).sup (fun i => (s (rep r) i).den)
  let b := fun r => max (q r) (max (n r) (max 1 (D r)))
  refine ⟨Finset.univ.sup b, ?_⟩
  intro x
  obtain ⟨r, hr⟩ := cover x
  have he : e x = e (rep r) := by
    funext i h
    exact congrFun (invariant _ _ (hr h)) i
  have hs : s x = s (rep r) := by
    funext i
    have hx : Tendsto (fun h : ℕ => e x i h / 2^h) atTop (nhds (s x i)) :=
      limit x i
    rw [he] at hx
    exact tendsto_nhds_unique hx (limit (rep r) i)
  have hb : b r ≤ Finset.univ.sup b := Finset.le_sup (f := b) (Finset.mem_univ r)
  simp only [b, max_le_iff] at hb
  change ∃ a m : ℕ, a ≤ Finset.univ.sup b ∧ m ≤ Finset.univ.sup b ∧ 0 < a ∧
    Recurs (e x) (s x) a m ∧ (∀ p, Period (e x) (s x) p → a ≤ p) ∧
    ∀ i, (s x i).den ≤ Finset.univ.sup b
  rw [he, hs]
  refine ⟨q r, n r, hb.1, hb.2.1, (good r).1, hn r,
    fun _ hp => Nat.find_min' (periodic r) hp, ?_⟩
  intro i
  by_cases hi : i ∈ support r
  · exact le_trans (Finset.le_sup (f := fun j => (s (rep r) j).den) hi) hb.2.2.2
  · rw [outside r i hi]
    exact hb.2.2.1

end Q473.X136
