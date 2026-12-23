import s05_delta_order_trace
import s05_divide_integral_det
import s05_corner

open Module Matrix InnerProductSpace Q473.CE74.GramTransport
open scoped RealInnerProductSpace
namespace Q473.CE74.OrderCorner

variable {T : Type*} [Ring T] {N : ℕ}

def cut (e : T) : T →ₗ[ℤ] T :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x => e * x * e
      map_zero' := by simp
      map_add' := by intro x y; rw [mul_add, add_mul] }

def form (A : T →+* Matrix (Fin N) (Fin N) ℤ) : LinearMap.BilinForm ℤ T :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x => AddMonoidHom.toIntLinearMap
        { toFun := fun y => trace (A x * A y)
          map_zero' := by simp
          map_add' := by intro y z; rw [map_add, mul_add, Matrix.trace_add] }
      map_zero' := by
        apply LinearMap.ext
        intro y
        change trace (A 0 * A y) = 0
        simp
      map_add' := by
        intro x z
        apply LinearMap.ext
        intro y
        change trace (A (x+z) * A y) = trace (A x * A y) + trace (A z * A y)
        rw [map_add, add_mul, Matrix.trace_add] }

theorem order_corner {g n : ℕ} {P : ℝ} (hm : 1 ≤ (8*g)) (hn : 1 ≤ n)
    (rank_bound : n ≤ 4*(8*g)^2) (hp : 1 ≤ P)
    {E V : Type*} [Ring E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : finrank ℝ V = n)
    (b : Basis (Fin n) ℤ E) (adj : E ≃ₗ[ℤ] E)
    (A : E →+* Matrix (Fin (2*(8*g))) (Fin (2*(8*g))) ℤ)
    (R : E →+* Matrix (Fin (2*(8*g))) (Fin (2*(8*g))) ℝ)
    (faithful : Function.Injective R)
    (U Q : Matrix (Fin (2*(8*g))) (Fin (2*(8*g))) ℝ) (inv : Q * U = 1)
    (basis : ∀ x, R x = U * (A x).map (Int.cast : ℤ → ℝ) * Q)
    (orth : ∀ x, R (adj x) = (R x)ᵀ)
    (f : E →ₗ[ℤ] V) (pair : ∀ x y, ⟪f x, f y⟫ = trace (R (adj x) * R y))
    (L : ℕ → ℝ) (first : L 1 ≤ ‖f 1‖)
    (step : ∀ i, 1 ≤ i → i < n →
      L (i+1) ≤ P^2 * max (L i) (Real.sqrt (2 * ((8*g : ℕ) : ℝ))))
    (attained : ∃ w : Fin n → E, LinearIndependent ℤ w ∧ ∀ i, ‖f (w i)‖ ≤ L n)
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : E) (i : Matrix (Fin (2*(8*g))) I ℤ) (p : Matrix I (Fin (2*(8*g))) ℤ)
    (split : p * i = 1) (he : A e = i * p)
    (a : Basis J ℤ (LinearMap.range (cut e))) :
    let B := form A
    let D := gram B b
    let D' := gram B (fun j => (a j).val)
    B.SeparatingLeft ∧ (∀ x, cut e (cut e x) = cut e x) ∧
    (∀ x y, B (cut e x) y = B x (cut e y)) ∧
    |D'.det| ≠ 0 ∧ |D'.det| ∣ |D.det| ∧
    (↑|D'.det| : ℝ) ≤ (2 * ((8*g : ℕ) : ℝ) * P ^ (4 * (4*(8*g)^2-1))) ^ (4*(8*g)^2) := by
  intro B D D'
  obtain ⟨tp, pos, _⟩ := Q473Plus.Norm1312.tracePair (8*g) adj A R faithful U Q inv basis orth
  have reg : B.SeparatingLeft := by
    intro x hx
    by_contra h
    have hz : trace (A x * A (adj x)) = 0 := hx (adj x)
    have ht := pos x h
    rw [tp, Matrix.trace_mul_comm, hz, zero_smul] at ht
    exact (lt_irrefl _) ht
  have inj : Function.Injective A := by
    intro x y h
    apply faithful
    rw [basis x, basis y, h]
  have cutA (x : E) : A (cut e x) = Q473.Corner.compress (i*p) (A x) := by
    change A (e*x*e) = (i*p) * A x * (i*p)
    rw [map_mul, map_mul, he]
  have idem (x : E) : cut e (cut e x) = cut e x := by
    apply inj
    rw [cutA, cutA]
    exact (Q473.Corner.corner i p split (A x) (A x)).2.1
  have self (x y : E) : B (cut e x) y = B x (cut e y) := by
    change trace (A (cut e x) * A y) = trace (A x * A (cut e y))
    rw [cutA, cutA]
    exact (Q473.Corner.corner i p split (A x) (A y)).2.2.1
  obtain ⟨_, _, _, nz, dvd, le⟩ :=
    Q473.S05Divide.integral_det B reg (cut e) idem self b a
  refine ⟨reg, idem, self, nz, dvd, ?_⟩
  have real_le : (↑|D'.det| : ℝ) ≤ (↑|D.det| : ℝ) := by
    exact_mod_cast (show |D'.det| ≤ |D.det| from le)
  exact real_le.trans (Q473.CE74.delta_order_trace hm hn rank_bound hp hd b adj A R
    faithful U Q inv basis orth f pair L first step attained)

end Q473.CE74.OrderCorner
