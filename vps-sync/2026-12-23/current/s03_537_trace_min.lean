import Mathlib

namespace Q473.TraceMin537

variable {n p : ℕ} [Fact p.Prime]

def depth (t : ℕ) (X : Matrix (Fin n) (Fin n) ℤ_[p]) : Prop :=
  ∀ i j, ∃ d : ℕ, t + i.val ≤ n * d + j.val ∧ (p : ℤ_[p]) ^ d ∣ X i j

private noncomputable def unitAt (u v : Fin n) (z : ℤ_[p]) : Matrix (Fin n) (Fin n) ℤ_[p] :=
  Matrix.of fun i j => if i = u ∧ j = v then z else 0

private theorem tr (u v : Fin n) (z : ℤ_[p]) :
    (unitAt u v z).trace = if u = v then z else 0 := by
  by_cases h : u = v
  · subst v
    simp [Matrix.trace, Matrix.diag_apply, unitAt]
  · have h' (i : Fin n) : ¬ (i = u ∧ i = v) := fun e => h (e.1.symm.trans e.2)
    simp [Matrix.trace, Matrix.diag_apply, unitAt, h', h]

private theorem make (hn : 3 ≤ n) (t d : ℕ) (u v k : Fin n)
    (hk : u = v → k ≠ u) (z : ℤ_[p]) (hz : (p : ℤ_[p]) ^ d ∣ z)
    (hd : t + u.val ≤ n * d + v.val) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ_[p], depth t X ∧ X.trace = 0 ∧
      (∀ i, X i v = if i = u then z else 0) ∧
      (∀ j, X u j = if j = v then z else 0) := by
  let w := if u = v then z else 0
  refine ⟨unitAt u v z - unitAt k k w, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases e : i = u ∧ j = v
    · obtain ⟨hi, hj⟩ := e
      subst u
      subst v
      refine ⟨d, hd, ?_⟩
      rw [Matrix.sub_apply]
      apply dvd_sub
      · simpa [unitAt] using hz
      · by_cases h : i = j
        · by_cases b : j = k <;> simp [unitAt, w, h, b, hz]
        · simp [unitAt, w, h]
    by_cases f : i = k ∧ j = k ∧ u = v
    · obtain ⟨hi, hj, he⟩ := f
      subst i
      subst j
      subst v
      refine ⟨d, by omega, ?_⟩
      have hku : k ≠ u := fun h => e ⟨h, h⟩
      simp [unitAt, w, hku, hz]
    have hzero : unitAt k k w i j = 0 := by
      by_cases b : u = v
      · have c : ¬ (i = k ∧ j = k) := fun a => f ⟨a.1, a.2, b⟩
        simp [unitAt, c]
      · simp [unitAt, w, b]
    refine ⟨t + i.val, ?_, by simp [hzero, show unitAt u v z i j = 0 by simp [unitAt, e]]⟩
    have h := Nat.mul_le_mul_right (t + i.val) (show 1 ≤ n by omega)
    omega
  · rw [Matrix.trace_sub, tr, tr]
    simp [w]
  · intro i
    by_cases h : u = v
    · subst v
      simp [unitAt, (hk rfl).symm]
    · simp [unitAt, w, h]
  · intro j
    by_cases h : u = v
    · subst v
      simp [unitAt, (hk rfl).symm]
    · simp [unitAt, w, h]

-- Zero-based indices give the two ceiling formulas in the paper.
def m (a s : ℕ) (j : Fin n) := if s + j.val < n then a else a + 1
def mDual (a s : ℕ) (j : Fin n) := if s ≤ j.val then a else a + 1

theorem witnesses (hn : 3 ≤ n) (a s : ℕ) (_hs : 0 < s) (hs : s < n) (j : Fin n) :
    (∃ X : Matrix (Fin n) (Fin n) ℤ_[p], depth (a*n+s) X ∧ X.trace = 0 ∧
      X.mulVec (Pi.single (⟨n-1, by omega⟩ : Fin n) 1) =
        Pi.single j ((p : ℤ_[p]) ^ m a s j)) ∧
    (∃ X : Matrix (Fin n) (Fin n) ℤ_[p], depth (a*n+s) X ∧ X.trace = 0 ∧
      (-X.transpose).mulVec (Pi.single (⟨0, by omega⟩ : Fin n) 1) =
        Pi.single j ((p : ℤ_[p]) ^ mDual a s j)) := by
  let l : Fin n := ⟨n-1, by omega⟩
  let f : Fin n := ⟨0, by omega⟩
  have ne : f ≠ l := by
    intro h
    have e := congrArg Fin.val h
    simp [f, l] at e
    omega
  constructor
  · have bound : a*n+s+j.val ≤ n*m a s j+l.val := by
      unfold m
      split <;> simp only [l, Nat.mul_add, Nat.mul_one, Nat.mul_comm n a] <;> omega
    obtain ⟨X, hx, ht, c, _⟩ := make hn (a*n+s) (m a s j) j l f
      (fun h e => ne (e.trans h)) ((p : ℤ_[p]) ^ m a s j) (dvd_refl _) bound
    refine ⟨X, hx, ht, ?_⟩
    rw [Matrix.mulVec_single_one]
    funext i
    change X i l = _
    rw [c]
    by_cases h : i = j <;> simp [h]
  · have bound : a*n+s+f.val ≤ n*mDual a s j+j.val := by
      unfold mDual
      split <;> simp only [f, Nat.mul_add, Nat.mul_one, Nat.mul_comm n a] <;> omega
    obtain ⟨X, hx, ht, _, r⟩ := make hn (a*n+s) (mDual a s j) f j l
      (fun _ => ne.symm) (-((p : ℤ_[p]) ^ mDual a s j)) (by simp) bound
    refine ⟨X, hx, ht, ?_⟩
    rw [Matrix.mulVec_single_one]
    funext i
    change -(X f i) = _
    rw [r]
    by_cases h : i = j <;> simp [h]

end Q473.TraceMin537
