import Mathlib

namespace Q473.CE74.Signed516

abbrev Index (n : ℕ) := Sum (Fin n) (Fin n)

def wt {n : ℕ} : Index n → ℤ
  | .inl i => (i.val : ℤ) + 1
  | .inr i => -((i.val : ℤ) + 1)

theorem bound {n : ℕ} (i : Index n) : -(n : ℤ) ≤ wt i ∧ wt i ≤ n := by
  cases i with
  | inl a => have := a.isLt; simp only [wt]; omega
  | inr a => have := a.isLt; simp only [wt]; omega

theorem difference {n : ℕ} (i j : Index n) :
    |wt j - wt i| ≤ 2 * (n : ℤ) := by
  have hi := bound i
  have hj := bound j
  rw [abs_le]
  omega

variable {A : Type*} [Ring A] {n : ℕ}

-- V x k means n times the valuation of x is at least k, including x = 0.
def P (V : A → ℤ → Prop) (t : ℤ) (X : Matrix (Fin n) (Fin n) A) : Prop :=
  ∀ i j, V (X i j) (t - ((j.val : ℤ) - i.val))

def Q (V : A → ℤ → Prop) (t : ℤ) (X : Matrix (Index n) (Index n) A) : Prop :=
  ∀ i j, V (X i j) (t - (wt j - wt i))

def diagDual (X Y : Matrix (Fin n) (Fin n) A) : Matrix (Index n) (Index n) A :=
  Matrix.fromBlocks X 0 0 (Matrix.transpose Y)

theorem depth (V : A → ℤ → Prop) (hz : ∀ k, V 0 k) (t : ℤ)
    (X Y : Matrix (Fin n) (Fin n) A) :
    Q V t (diagDual X Y) ↔ P V t X ∧ P V t Y := by
  constructor
  · intro h
    constructor
    · intro i j
      have a := h (.inl i) (.inl j)
      change V (X i j) (t - (((j.val : ℤ) + 1) - (i.val + 1))) at a
      simpa using a
    · intro i j
      have a := h (.inr j) (.inr i)
      change V (Y i j) (t - (-((i.val : ℤ) + 1) - -((j.val : ℤ) + 1))) at a
      rw [show -((i.val : ℤ) + 1) - -((j.val : ℤ) + 1) = j.val - (i.val : ℤ) by ring] at a
      exact a
  · rintro ⟨hx,hy⟩ i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change V (X i j) (t - (((j.val : ℤ) + 1) - (i.val + 1)))
        simpa using hx i j
      | inr j => exact hz _
    | inr i =>
      cases j with
      | inl j => exact hz _
      | inr j =>
        change V (Y j i) (t - (-((j.val : ℤ) + 1) - -((i.val : ℤ) + 1)))
        rw [show -((j.val : ℤ) + 1) - -((i.val : ℤ) + 1) = i.val - (j.val : ℤ) by ring]
        exact hy j i

theorem embedded (V : A → ℤ → Prop) (hz : ∀ k, V 0 k) (t : ℤ)
    (B : Subgroup (Matrix (Fin n) (Fin n) A)ˣ)
    (hp : ∀ g ∈ B, P V t (g.val - 1)) (g : (Matrix (Fin n) (Fin n) A)ˣ)
    (hg : g ∈ B) :
    Q V t (diagDual (g.val - 1) ((g⁻¹).val - 1)) :=
  (depth V hz t _ _).2 ⟨hp g hg, hp _ (B.inv_mem hg)⟩

theorem principal (V : A → ℤ → Prop)
    (mono : ∀ x a b, a ≤ b → V x b → V x a)
    (r k : ℤ) (hk : r + 10 * (n : ℤ) ≤ n * k)
    (G : Set (Matrix (Index n) (Index n) A)) :
    {g | g ∈ G ∧ ∀ i j, V ((g - 1) i j) (n * k)} ⊆
      {g | g ∈ G ∧ Q V (r + 8 * (n : ℤ)) (g - 1)} := by
  rintro g ⟨hg,h⟩
  refine ⟨hg, fun i j => mono _ _ _ ?_ (h i j)⟩
  have hd := (abs_le.mp (difference i j)).1
  omega

theorem normalize {R : Type*} [Ring R] (D : ℤ → AddSubgroup R)
    (down : ∀ a b, a ≤ b → D b ≤ D a)
    (prod : ∀ a b x y, x ∈ D a → y ∈ D b → x*y ∈ D (a+b))
    (r v : ℤ) (hr : 0 ≤ r) (g : Rˣ) (x : R)
    (hg : g.val - 1 ∈ D r) (hi : (g⁻¹).val - 1 ∈ D r)
    (hx : x - 1 ∈ D v) : g.val * x * (g⁻¹).val - 1 ∈ D v := by
  have h : g.val * (x - 1) ∈ D v := by
    have a := down v (r+v) (by omega) (prod r v _ _ hg hx)
    convert (D v).add_mem a hx using 1
    noncomm_ring
  have b := down v (v+r) (by omega) (prod v r _ _ h hi)
  have e : g.val * x * (g⁻¹).val - 1 =
      g.val * (x - 1) * ((g⁻¹).val - 1) + g.val * (x - 1) := by
    calc
      _ = g.val * x * (g⁻¹).val - g.val * (g⁻¹).val := by
        have cancel : g.val * (g⁻¹).val = 1 := g.val_inv
        rw [cancel]
      _ = _ := by noncomm_ring
  rw [e]
  exact (D v).add_mem b h

end Q473.CE74.Signed516
