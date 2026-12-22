import Q473Plus.Effect.RightRegular
import Q473Plus.Effect.HomologyMetric
namespace Q473Plus.Effect.CornerTransport
open Matrix
open scoped Matrix.Norms.Frobenius
variable {R : Type} [Ring R] {k n : ℕ}
set_option maxHeartbeats 1500000
theorem homology_regular_gram (D : Coordinates (1:R) k) (s : R →+ R)
    (f : R →+* Matrix (Fin n) (Fin n) ℝ) (inj : Function.Injective f)
    (adj : ∀ x, f (s x) = (f x)ᴴ) (rat : ∀ x, ∃ z : ℤ, (f x).trace = (z : ℝ)) :
    ∃ G : Matrix (Fin k) (Fin k) ℝ, G.PosDef ∧ ∀ x,
      ((D.action x).map (Int.castRingHom ℝ))ᵀ * G =
        G * (D.action (s x)).map (Int.castRingHom ℝ) := by
  let T : R →+ R →+ ℝ :=
    { toFun := fun x =>
        { toFun := fun y => (f (x * s y)).trace
          map_zero' := by simp
          map_add' := by intros; simp [mul_add] }
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [add_mul] }
  have formula (x y : R) : T x y = (f x * (f y)ᴴ).trace := by
    change (f (x * s y)).trace = _
    rw [map_mul,adj]
  have sym (x y : R) : T x y = T y x := by
    rw [formula,formula,← star_trivial (f x * (f y)ᴴ).trace,← trace_conjTranspose,
      conjTranspose_mul,conjTranspose_conjTranspose]
  let B := basisElement D
  let G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => T (B i) (B j)
  have ps : G.PosSemidef := by
    let A : Matrix (Fin n × Fin n) (Fin k) ℝ := Matrix.of fun t i => f (B i) t.1 t.2
    have eq : G = Aᴴ * A := by
      ext i j
      change T (B i) (B j) = _
      rw [formula]
      simp [trace,Matrix.mul_apply,Fintype.sum_prod_type,A]
    rw [eq]
    exact posSemidef_conjTranspose_mul_self _
  have expand (v : Fin k → ℤ) (y : R) :
      T (D.decode v) y = ∑ j, (v j : ℝ) * T (B j) y := by
    rw [sym,basis_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_zsmul,zsmul_eq_mul,sym y]
  refine ⟨G,ps.posDef_iff_det_ne_zero.mpr ?_,?_⟩
  · choose z hz using rat
    let H : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => z (B i * s (B j))
    have eq : G = H.map (Int.castRingHom ℝ) := by
      ext i j
      exact hz _
    intro h
    rw [eq] at h
    change ((Int.castRingHom ℝ).mapMatrix H).det = 0 at h
    rw [← RingHom.map_det] at h
    have det : H.det = 0 := by simpa using h
    obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det
    have zero (i : Fin k) : T (D.decode v) (B i) = 0 := by
      rw [expand]
      have row := congrFun hker i
      change ∑ j, H i j * v j = 0 at row
      have row' : ∑ j, (H i j : ℝ) * (v j : ℝ) = 0 := by exact_mod_cast row
      rw [← row']
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm,sym (B j)]
      exact congrArg (fun a : ℝ => a * (v j : ℝ)) (hz _)
    have norm : ‖f (D.decode v)‖ ^ 2 = 0 := by
      rw [Coleman.real_frobenius,trace_mul_comm,← formula,expand]
      exact Finset.sum_eq_zero fun i _ => by rw [sym,zero,mul_zero]
    exact hv (decode_inj D (inj (by rw [map_zero,map_zero]; exact norm_eq_zero.mp (by nlinarith))))
  · intro x
    have col (i : Fin k) (a : R) :
        D.decode (fun j => D.action a j i) = B i * a := by
      change _ = D.decode (Pi.single i 1) * a
      rw [← D.right]
      simp
      rfl
    ext i j
    have t : T (B i * x) (B j) = T (B j * s x) (B i) := by
      rw [sym _ (B i),formula,formula,map_mul,map_mul,adj,conjTranspose_mul,
        conjTranspose_conjTranspose,mul_assoc]
    rw [← col,← col,expand,expand] at t
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Int.coe_castRingHom]
    refine t.trans (Finset.sum_congr rfl fun l _ => ?_)
    change _ = T (B i) (B l) * _
    rw [sym (B l),mul_comm]
end Q473Plus.Effect.CornerTransport
