import Mathlib
namespace Q473.TorsionImage18031
variable (p : ℕ) (T : Type*) [AddCommGroup T]
def tower1735 : AddSubgroup (ℕ → T) where
  carrier := {t | (∀ n, p ^ n • t n = 0) ∧
    ∀ m n : ℕ, m ≤ n → p ^ (n - m) • t n = t m}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨fun n => by simp [smul_add, hx.1 n, hy.1 n],
      fun m n h => by simp [smul_add, hx.2 m n h, hy.2 m n h]⟩
  neg_mem' := by
    intro x hx
    exact ⟨fun n => by simp [hx.1 n], fun m n h => by simp [hx.2 m n h]⟩

variable {T}

def lattice (n : ℕ) (W : AddSubgroup T) : AddSubgroup (ℕ → T) where
  carrier := {t | t ∈ tower1735 p T ∧ t n ∈ W}
  zero_mem' := ⟨(tower1735 p T).zero_mem, W.zero_mem⟩
  add_mem' := fun hx hy => ⟨(tower1735 p T).add_mem hx.1 hy.1, W.add_mem hx.2 hy.2⟩
  neg_mem' := fun hx => ⟨(tower1735 p T).neg_mem hx.1, W.neg_mem hx.2⟩

theorem lift_coordinate (onto : Function.Surjective (fun x : T => p • x))
    (n : ℕ) (x : T) (hx : p^n • x = 0) :
    ∃ t ∈ tower1735 p T, t n = x := by
  classical
  have roots : ∀ y : T, ∃ z : T, p • z = y := onto
  choose root hr using roots
  let u : ℕ → T := Nat.rec (motive := fun _ => T) x (fun _ y => root y)
  have stepU (k : ℕ) : p • u (k+1) = u k := hr (u k)
  let t := fun m : ℕ => p^(n-m) • u (m-n)
  have step (m : ℕ) : p • t (m+1) = t m := by
    dsimp only [t]
    by_cases h : m < n
    · rw [show m+1-n = 0 by omega, show m-n = 0 by omega,
        show n-m = n-(m+1)+1 by omega, pow_succ', mul_smul]
    · rw [show n-(m+1) = 0 by omega, show n-m = 0 by omega,
        show m+1-n = m-n+1 by omega, pow_zero, one_smul, one_smul, stepU]
  have compat (a b : ℕ) (hab : a ≤ b) : p^(b-a) • t b = t a := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b h ih =>
      rw [show b+1-a = b-a+1 by omega, pow_succ, mul_smul, step, ih]
  have tn : t n = x := by simp [t, u]
  refine ⟨t, ⟨?_, compat⟩, tn⟩
  intro k
  have h0 := compat 0 k (Nat.zero_le k)
  have h1 := compat 0 n (Nat.zero_le n)
  rw [Nat.sub_zero] at h0
  rw [Nat.sub_zero, tn, hx] at h1
  exact h0.trans h1.symm

theorem torsion_image (onto : Function.Surjective (fun x : T => p • x))
    (n b : ℕ) (W : AddSubgroup T) (hw : ∀ x ∈ W, p^n • x = 0) (f : T →+ T) :
    let proj := fun t : ℕ → T => t n
    let Λ := (lattice p n W : Set (ℕ → T))
    proj '' Λ = (W : Set T) ∧
    proj '' ((fun t : ℕ → T => fun k => f (t k)) '' (tower1735 p T : Set (ℕ → T))) =
      f '' {x : T | p^n • x = 0} ∧
    proj '' ((fun t : ℕ → T => p^b • t) '' Λ) =
      (fun x : T => p^b • x) '' (W : Set T) := by
  intro proj Λ
  have hΛ : proj '' Λ = (W : Set T) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht.2
    · intro hx
      obtain ⟨t, ht, eq⟩ := lift_coordinate p onto n x (hw x hx)
      exact ⟨t, ⟨ht, eq.symm ▸ hx⟩, eq⟩
  refine ⟨hΛ, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t n, ht.1 n, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t, ht, eq⟩ := lift_coordinate p onto n x hx
      exact ⟨_, ⟨t, ht, rfl⟩, congrArg f eq⟩
  · ext y
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t n, ht.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ proj '' Λ := by rw [hΛ]; exact hx
      obtain ⟨t, ht, eq⟩ := hx'
      exact ⟨_, ⟨t, ht, rfl⟩, congrArg (fun z : T => p^b • z) eq⟩

end Q473.TorsionImage18031
