import M02

namespace Audit.N02
open Matrix

variable {K δ : Type*} [Field K] [Fintype δ] [DecidableEq δ]

def minor (k : ℕ) (X : Matrix δ δ K) (i j : Fin k → δ) : K :=
  (X.submatrix i j).det

theorem two_sided (k : ℕ) (A B U V : Matrix δ δ K)
    (left : U * A = 1) (right : B * V = 1)
    (p : K) (t : δ → ℕ)
    (expand : ∀ (L X R : Matrix δ δ K) (i j : Fin k → δ),
      ∃ s : Finset ((Fin k → δ) × (Fin k → δ)),
        minor k (L * X * R) i j =
          ∑ z ∈ s, minor k L i z.1 * minor k X z.1 z.2 * minor k R z.2 j)
    (v : K → ℤ) (mul : ∀ x y : K, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y)
    (sum : ∀ (s : Finset ((Fin k → δ) × (Fin k → δ)))
      (f : ((Fin k → δ) × (Fin k → δ)) → K) (b : ℤ),
      (∀ z ∈ s, f z ≠ 0 → b ≤ v (f z)) →
      (∑ z ∈ s, f z) ≠ 0 → b ≤ v (∑ z ∈ s, f z))
    (c : ℤ)
    (bounds : ∀ L ∈ ({A,B,U,V} : Set (Matrix δ δ K)), ∀ i j,
      minor k L i j ≠ 0 → -c ≤ v (minor k L i j)) :
    let D := diagonal (fun i => p ^ t i)
    let low := fun (X : Matrix δ δ K) (b : ℤ) =>
      ∀ i j, minor k X i j ≠ 0 → b ≤ v (minor k X i j)
    ∀ b, (low D b → low (A * D * B) (b - 2*c)) ∧
      (low (A * D * B) b → low D (b - 2*c)) := by
  intro D low
  have step (L X R : Matrix δ δ K)
      (hl : L ∈ ({A,B,U,V} : Set (Matrix δ δ K)))
      (hr : R ∈ ({A,B,U,V} : Set (Matrix δ δ K)))
      (b : ℤ) (hx : low X b) : low (L * X * R) (b - 2*c) := by
    intro i j
    obtain ⟨s, hs⟩ := expand L X R i j
    rw [hs]
    refine sum s _ _ ?_
    intro z _ hn
    have hlx := left_ne_zero_of_mul hn
    have hr' := right_ne_zero_of_mul hn
    have hl' := left_ne_zero_of_mul hlx
    have hx' := right_ne_zero_of_mul hlx
    rw [mul _ _ hlx hr', mul _ _ hl' hx']
    have h₁ := bounds L hl i z.1 hl'
    have h₂ := hx z.1 z.2 hx'
    have h₃ := bounds R hr z.2 j hr'
    omega
  intro b
  refine ⟨step A D B (by simp) (by simp) b, ?_⟩
  intro h
  have reverse := step U (A * D * B) V (by simp) (by simp) b h
  have cancel : U * (A * D * B) * V = D := by
    rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc U, left, one_mul,
      Matrix.mul_assoc, right, mul_one]
  rw [cancel] at reverse
  exact reverse

end Audit.N02
