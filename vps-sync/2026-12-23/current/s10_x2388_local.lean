import Mathlib

namespace Q473.CE74.Ray2388
open Filter
noncomputable section

variable {G H : Type*} [Group G] [Group H]
variable {d : ℕ → ℕ} (sheet : ∀ n, G →* Equiv.Perm (Fin (d n)))

def ratio (g : G) (n : ℕ) : ℝ :=
  (Nat.card {x : Fin (d n) // sheet n g x = x} : ℝ) / d n

theorem ratio_conj (b g : G) :
    ratio sheet (b * g * b⁻¹) = ratio sheet g := by
  funext n
  let p := sheet n b
  let q := sheet n g
  have act (x : Fin (d n)) :
      sheet n (b * g * b⁻¹) (p x) = p (q x) := by
    simp [p, q, Equiv.Perm.mul_apply]
  have iffFix (x : Fin (d n)) :
      q x = x ↔ sheet n (b * g * b⁻¹) (p x) = p x := by
    rw [act, p.injective.eq_iff]
  let e : {x // sheet n g x = x} ≃
      {x // sheet n (b * g * b⁻¹) x = x} :=
    Equiv.subtypeEquiv p iffFix
  unfold ratio
  rw [Nat.card_congr e]

def Test (T : G →* H) (g : G) : Prop :=
  ∀ a : ℕ, 0 < a → T (g ^ a) ≠ 1 →
    Tendsto (ratio sheet (g ^ a)) atTop (nhds 0)

theorem test_conj (T : G →* H) (b g : G) (h : Test sheet T g) :
    Test sheet T (b * g * b⁻¹) := by
  intro a ha hn
  have hp : (b * g * b⁻¹) ^ a = b * g ^ a * b⁻¹ := by
    clear ha hn
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ, ih, pow_succ]; group
  rw [hp, ratio_conj]
  apply h a ha
  intro he
  apply hn
  rw [hp, map_mul, map_mul, he, map_inv, mul_one, mul_inv_cancel]

abbrev Lattice (r : ℕ) := Multiplicative (Fin r → ℤ)

def ray {r : ℕ} (v : Fin r → ℕ) : Lattice r :=
  Multiplicative.ofAdd (fun i => (v i : ℤ))

/-- The local chart map sends the coordinate lattice to commuting meridians.
Testing positive weights on faces covers all nonzero subdivision vectors. -/
theorem subdivision {S : Type*} (r : S → ℕ)
    (chart : ∀ s, Lattice (r s) →* G) (T : G →* H)
    (tests : ∀ s (face : Finset (Fin (r s))), face.Nonempty →
      ∀ w : Fin (r s) → ℕ, (∀ i ∈ face, 0 < w i) →
      Test sheet T (chart s (ray (fun i => if i ∈ face then w i else 0))))
    (s : S) (v : Fin (r s) → ℕ) (hv : ∃ i, v i ≠ 0) (b : G) :
    Test sheet T (b * chart s (ray v) * b⁻¹) := by
  apply test_conj
  let face := Finset.univ.filter (fun i => 0 < v i)
  have mem (i) : i ∈ face ↔ 0 < v i := by simp [face]
  obtain ⟨j, hj⟩ := hv
  have h := tests s face ⟨j, (mem j).2 (Nat.pos_of_ne_zero hj)⟩
    v (fun i hi => (mem i).1 hi)
  have eq : (fun i => if i ∈ face then v i else 0) = v := by
    funext i
    by_cases hi : i ∈ face
    · simp [hi]
    · have hz := mt (mem i).2 hi
      simp [hi, Nat.eq_zero_of_not_pos hz]
  rw [eq] at h
  exact h

end
end Q473.CE74.Ray2388
