import Mathlib
namespace Q473Plus.Effect.Payload
open Matrix Polynomial

def graphPolarMatrix (s : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![2*s,s;s,2*s]

theorem graph_smith (s : ℤ) :
    ∃ U V : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧ V.det = 1 ∧
      U * graphPolarMatrix s * V = !![s,0;0,3*s] := by
  refine ⟨!![0,1;-1,2],!![1,-2;0,1],?_,?_,?_⟩
  · norm_num [Matrix.det_fin_two]
  · norm_num [Matrix.det_fin_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, graphPolarMatrix] <;> ring

theorem graph_polar_det (s : ℤ) : (graphPolarMatrix s).det = 3 * s^2 := by
  simp [Matrix.det_fin_two, graphPolarMatrix]
  ring

theorem graph_euler {s χ : ℤ} {a : ℕ} (pos : 0 ≤ χ)
    (deg : χ^2 = (graphPolarMatrix s).det ^ (2*a)) :
    χ = 3^a * s^(2*a) := by
  rw [graph_polar_det, mul_comm 2 a, pow_mul] at deg
  rw [pow_mul]
  apply (sq_eq_sq₀ pos (by positivity)).mp
  rw [deg, mul_pow, ← pow_mul]

private theorem eventual_poly_eq {P Q : ℤ[X]} {T : ℤ}
    (h : ∀ t : ℤ, T ≤ t → P.eval t = Q.eval t) : P = Q :=
  P.eq_of_infinite_eval_eq Q ((Set.Ici_infinite T).mono fun t ht => h t ht)

theorem hilbert_polynomials {N a : ℕ} (hn : 0 < N) {T : ℤ}
    (A D G : ℤ[X])
    (χ : ℤ → ℤ)
    (rr : ∀ s : ℤ, 0 < s → 0 ≤ χ s ∧ (χ s)^2 = s^(2*a))
    (ambient : ∀ t : ℤ, T ≤ t → A.eval t = χ (2*N*t))
    (divisor : ∀ t : ℤ, T ≤ t → A.eval t = χ (2*N*t-1) + D.eval t)
    (graph : ∀ t : ℤ, T ≤ t → 0 ≤ G.eval t ∧
      (G.eval t)^2 = (graphPolarMatrix (2*N*t)).det^(2*a)) :
    A = (2*(N : ℤ[X])*X)^a ∧
    D = (2*(N : ℤ[X])*X)^a - (2*(N : ℤ[X])*X-1)^a ∧
    G = 3^a * (2*(N : ℤ[X])*X)^(2*a) := by
  have vals (t : ℤ) (ht : max T 1 ≤ t) :
      A.eval t = (2*(N : ℤ)*t)^a ∧
      A.eval t - D.eval t = (2*(N : ℤ)*t-1)^a := by
    obtain ⟨htT,ht1⟩ := max_le_iff.mp ht
    have hs : 1 < 2*(N : ℤ)*t := by
      have h : 0 < (N : ℤ)*t := by positivity
      rw [mul_assoc]
      omega
    have evalχ (s : ℤ) (h : 0 < s) : χ s = s^a := by
      obtain ⟨pos,deg⟩ := rr s h
      rw [mul_comm 2 a, pow_mul] at deg
      exact (sq_eq_sq₀ pos (by positivity)).mp deg
    refine ⟨(ambient t htT).trans (evalχ _ (by omega)), ?_⟩
    rw [divisor t htT, add_sub_cancel_right]
    exact evalχ _ (by omega)
  refine ⟨eventual_poly_eq (T := max T 1) ?_, eventual_poly_eq (T := max T 1) ?_,
    eventual_poly_eq (T := T) ?_⟩
  · intro t ht
    simpa using (vals t ht).1
  · intro t ht
    obtain ⟨ea,ed⟩ := vals t ht
    simp
    linarith
  · intro t ht
    simpa using graph_euler (graph t ht).1 (graph t ht).2
end Q473Plus.Effect.Payload
