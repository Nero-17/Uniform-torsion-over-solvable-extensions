import s04_1127_1
import s04_1127_2_pair_a
import s04_1127_2_pair_b

namespace Q473.CE74.SameSegre1127
open AdditionGraph1127B

variable {P A D G : Type*} [AddCommGroup P] [AddCommGroup A]
  [AddCommGroup D] [AddCommGroup G]
  (a N : ℕ) (θ u p : P) (inv dbl : P →+ P)
  (tr : P →+ (A →+ D)) (lam : A ≃+ D)
  (ht : inv θ = θ) (hu : inv u = u)
  (rt : ∀ x, tr θ x = lam x) (ru : ∀ x, tr u x = lam x)
  (zeroLaw : ∀ v, tr v = 0 → inv v = -v)
  (diag : p = dbl θ - (2 : ℕ) • θ) (four : dbl θ = (4 : ℕ) • θ)
  (χA χΘ : P → ℤ)
  (rr : ∀ k : ℤ, χA (k • θ) = k ^ a)
  (divisor : ∀ k : ℤ, χA (k • θ) = χA ((k - 1) • θ) + χΘ (k • θ))

include ht hu rt ru zeroLaw diag four rr divisor

theorem firstPair (t : ℤ) :
    let B := N • p
    let k := 2 * (N : ℤ) * t
    t • B = k • θ ∧ χA (t • B) = k ^ a ∧
      χΘ (t • B) = k ^ a - (k - 1) ^ a := by
  intro B k
  have hB : B = (2*N) • θ :=
    (Theta1127.identify N θ u p inv dbl tr lam ht hu rt ru zeroLaw diag four).1
  have grade : t • B = k • θ := by
    have hk : k = t * ((↑(2*N : ℕ)) : ℤ) := by
      dsimp [k]
      push_cast
      ring
    rw [hB, hk, mul_smul t ((↑(2*N : ℕ)) : ℤ) θ, Nat.cast_smul_eq_nsmul ℤ]
  refine ⟨grade, ?_⟩
  rw [grade]
  exact Hilbert1127.group_and_theta a N (fun j => χA (j • θ))
    (fun j => χΘ (j • θ)) rr divisor t

theorem sameGrading (f₁ f₂ fs : P →+ G) (pol : G →+ ℤ × ℤ × ℤ) (χG : G → ℤ)
    (h₁ : ∀ q : ℤ, pol (f₁ (q • θ)) = pull q 1 0)
    (h₂ : ∀ q : ℤ, pol (f₂ (q • θ)) = pull q 0 1)
    (hs : ∀ q : ℤ, pol (fs (q • θ)) = pull q 1 1)
    (rrG : ∀ v, χG v = determinant (pol v) ^ a) (t : ℤ) :
    let B := N • p
    let S := f₁ B + f₂ B + fs B
    let k := 2 * (N : ℤ) * t
    t • B = k • θ ∧
    t • S = f₁ (k • θ) + f₂ (k • θ) + fs (k • θ) ∧
    (χA (t • B) = k ^ a ∧ χΘ (t • B) = k ^ a - (k - 1) ^ a) ∧
    χG (t • S) = 3 ^ a * k ^ (2*a) := by
  intro B S k
  obtain ⟨grade, pair⟩ := firstPair a N θ u p inv dbl tr lam ht hu rt ru zeroLaw
    diag four χA χΘ rr divisor t
  have segre : t • S = f₁ (k • θ) + f₂ (k • θ) + fs (k • θ) := by
    change t • B = k • θ at grade
    dsimp only [S]
    rw [smul_add, smul_add, ← map_zsmul, ← map_zsmul, ← map_zsmul, grade]
  refine ⟨grade, segre, pair, ?_⟩
  let factor := fun q x y : ℤ =>
    (x*x-x*y) • f₁ (q • θ) + (y*y-x*y) • f₂ (q • θ) + (x*y) • fs (q • θ)
  have hp : ∀ q x y, pol (factor q x y) = pull q x y := by
    intro q x y
    dsimp only [factor]
    rw [map_add, map_add, pol.map_zsmul (x*x-x*y) (f₁ (q • θ)),
      pol.map_zsmul (y*y-x*y) (f₂ (q • θ)), pol.map_zsmul (x*y) (fs (q • θ)),
      h₁ q, h₂ q, hs q]
    ext <;> simp [pull, zsmul_eq_mul] <;> ring
  have graph := graphHilbert a (N : ℤ) t factor pol χG hp rrG
  rw [segre]
  simpa [factor, k] using graph

end Q473.CE74.SameSegre1127
