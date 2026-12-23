import Mathlib

namespace Q473.Log2163
open Filter Topology

variable {A : Type} [Ring A]

def conjT (x z : A) (y : A) := x * y * z - y

/-- Apply the commuting product law to the two regular representations. -/
theorem conjugation (x z : A) (log : A → A) (Log : (A → A) → A → A)
    (addLog : ∀ f g : A → A, Function.Commute f g →
      f = (fun y => x * y) → g = (fun y => y * z) →
      Log (f ∘ g) = Log f + Log g)
    (left : Log (fun y => x * y) = fun y => log x * y)
    (right : Log (fun y => y * z) = fun y => y * log z)
    (inv : log z = - log x) (y : A) :
    Log (fun w => x * w * z) y = log x * y - y * log x := by
  have h := addLog (fun w => x * w) (fun w => w * z)
    (fun w => (mul_assoc x w z).symm) rfl rfl
  rw [left, right, inv] at h
  have e : (fun w => x * w * z) =
      (fun w => x * w) ∘ (fun w => w * z) := by
    funext w
    exact mul_assoc x w z
  rw [e, h]
  simp [sub_eq_add_neg]

variable [UniformSpace A] [IsUniformAddGroup A] [NonarchimedeanAddGroup A]
  [CompleteSpace A] [T2Space A]

/-- Each complete block of rank-many iterations gains two filtration steps. -/
theorem blocks (F : ℤ → AddSubgroup A) (T : A → A) (r : ℕ)
    (stable : ∀ y ∈ F 0, T y ∈ F 0)
    (ch : ∀ i, ∀ y ∈ F i, T^[r] y ∈ F (i+2))
    (y : A) (hy : y ∈ F 0) (j : ℕ) :
    T^[j] y ∈ F (2 * (↑(j/r) : ℤ)) := by
  have base (k : ℕ) : T^[k] y ∈ F 0 := by
    induction k with
    | zero => exact hy
    | succ k ih => rw [Function.iterate_succ_apply']; exact stable _ ih
  have step (q : ℕ) : T^[r*q + j%r] y ∈ F (2 * (q : ℤ)) := by
    induction q with
    | zero => simpa using base (j%r)
    | succ q ih =>
      rw [Nat.mul_succ, add_comm (r*q) r, add_assoc, Function.iterate_add_apply]
      rw [show 2 * (↑(q+1) : ℤ) = 2 * (q : ℤ) + 2 by push_cast; ring]
      exact ch _ _ ih
  simpa only [Nat.div_add_mod] using step (j/r)

theorem series (F : ℤ → AddSubgroup A) (dec : Antitone F)
    (basis : ∀ U ∈ 𝓝 (0 : A), ∃ m : ℕ, (F m : Set A) ⊆ U)
    (closed : ∀ i, IsClosed (F i : Set A))
    (x z y : A) (hy : y ∈ F 0) (r N : ℕ)
    (stable : ∀ w ∈ F 0, conjT x z w ∈ F 0)
    (ch : ∀ i, ∀ w ∈ F i, (conjT x z)^[r] w ∈ F (i+2))
    (coeff : ℕ → A → A) (v : ℕ → ℤ)
    (loss : ∀ j i, ∀ w ∈ F i, coeff j w ∈ F (i - v j))
    (bound : ∀ n : ℕ, -2*(N : ℤ) ≤ 2*(↑((n+1)/r) : ℤ) - v (n+1))
    (growth : Tendsto (fun n : ℕ => 2*(↑((n+1)/r) : ℤ) - v (n+1)) atTop atTop) :
    let b := fun n : ℕ => coeff (n+1) ((conjT x z)^[n+1] y)
    Summable b ∧ (∑' n, b n) ∈ F (-2*(N : ℤ)) := by
  intro b
  have mem (n : ℕ) : b n ∈ F (2*(↑((n+1)/r) : ℤ) - v (n+1)) :=
    loss _ _ _ (blocks F _ r stable ch y hy (n+1))
  have hs : Summable b := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨m, hm⟩ := basis U hU
    filter_upwards [growth.eventually (eventually_ge_atTop (m : ℤ))] with n hn
    exact hm (dec hn (mem n))
  refine ⟨hs, (closed _).mem_of_tendsto hs.hasSum ?_⟩
  apply Eventually.of_forall
  intro s
  exact AddSubgroup.sum_mem _ (fun n _ => dec (bound n) (mem n))

end Q473.Log2163
