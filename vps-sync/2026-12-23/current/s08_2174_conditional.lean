import Mathlib

namespace Q473Plus.Exact.Deep2174
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (B : L →ₗ[R] L →ₗ[R] L) (p : R)

def derived : Submodule R L :=
  Submodule.span R {z | ∃ x y, B x y = z}

theorem bracket_mem (x y : L) : B x y ∈ derived B :=
  Submodule.subset_span ⟨x, y, rfl⟩

theorem deep
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (small : ∀ x y, ∃ u, B x y = p ^ 12 • u)
    (x d : L) (hd : d ∈ derived B) :
    ∃ u ∈ derived B, B x d = p ^ 12 • u := by
  unfold derived at hd
  induction hd using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, w, rfl⟩ := hz
    obtain ⟨u, hu⟩ := small x y
    obtain ⟨v, hv⟩ := small x w
    refine ⟨B u w + B y v, (derived B).add_mem (bracket_mem B u w)
      (bracket_mem B y v), ?_⟩
    rw [jac, hu, hv, map_smul, LinearMap.smul_apply, map_smul, smul_add]
  | zero => exact ⟨0, (derived B).zero_mem, by simp⟩
  | add y z _ _ ih ik =>
    obtain ⟨u, hu, eu⟩ := ih
    obtain ⟨v, hv, ev⟩ := ik
    exact ⟨u + v, (derived B).add_mem hu hv, by rw [map_add, eu, ev, smul_add]⟩
  | smul a y _ ih =>
    obtain ⟨u, hu, eu⟩ := ih
    exact ⟨a • u, (derived B).smul_mem a hu, by rw [map_smul, eu, smul_comm]⟩

def iter (d : L) : List L → L
  | [] => d
  | x :: xs => B x (iter d xs)

theorem iter_depth
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (small : ∀ x y, ∃ u, B x y = p ^ 12 • u)
    (a : ℕ) (d : L) (hd : d ∈ derived B) (xs : List L) :
    ∃ u ∈ derived B, iter B (p ^ a • d) xs = p ^ (a + 12 * xs.length) • u := by
  induction xs with
  | nil => exact ⟨d, hd, by simp [iter]⟩
  | cons x xs ih =>
    obtain ⟨u, hu, eu⟩ := ih
    obtain ⟨v, hv, ev⟩ := deep B p jac small x u hu
    refine ⟨v, hv, ?_⟩
    rw [iter, eu, map_smul, ev, smul_smul, ← pow_add, List.length_cons,
      Nat.mul_succ, Nat.add_assoc]

theorem coefficient_bound (a j c : ℤ) (hj : 3 ≤ j) (hc : -3 * j ≤ c) :
    a + 1 ≤ a + 12 * (j - 2) - 3 * j ∧
    a + 12 * (j - 2) - 3 * j ≤ a + 12 * (j - 2) + c := by
  omega

end Q473Plus.Exact.Deep2174
