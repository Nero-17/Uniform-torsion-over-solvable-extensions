import Q473.Polar.DualGram

/-!
# Short rational bases and integral trace pairings

The algebra may vary with the ring. The argument uses only anisotropy,
integrality and the Cauchy bound for the rational pairing.
-/

namespace Q473.Polar

theorem trace_gram_det_ne_zero {n : ℕ} {A : Type*} [AddCommGroup A] [Module ℚ A]
    (b : Module.Basis (Fin n) ℚ A) (pair : A →ₗ[ℚ] A →ₗ[ℚ] ℚ)
    (hdef : ∀ x, pair x x = 0 → x = 0)
    (gram : Matrix (Fin n) (Fin n) ℤ)
    (hgram : ∀ k l, pair (b k) (b l) = (gram k l : ℚ)) :
    gram.det ≠ 0 := by
  have hnd : pair.Nondegenerate :=
    ⟨fun x hx => hdef x (hx x), fun y hy => hdef y (hy y)⟩
  have hmatrix : LinearMap.BilinForm.toMatrix b pair = (Int.castRingHom ℚ).mapMatrix gram := by
    ext k l
    rw [LinearMap.BilinForm.toMatrix_apply]
    exact hgram k l
  have hdet := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (B := pair) b).mp hnd
  rw [hmatrix, ← RingHom.map_det] at hdet
  intro hz
  exact hdet (by rw [hz, map_zero])

/-- A uniform length bound on integral rational bases gives finitely many
isomorphism classes of rings, without fixing the rational algebra. -/
theorem finite_ring_representatives_of_trace {n : ℕ} {ι : Type*}
    (R A : ι → Type*) [∀ i, Ring (R i)] [∀ i, NormedRing (A i)] [∀ i, Algebra ℚ (A i)]
    (b : ∀ i, Module.Basis (Fin n) ℚ (A i)) (f : ∀ i, R i →+* A i)
    (hinj : ∀ i, Function.Injective (f i)) (hb : ∀ i k, ∃ x, f i x = b i k)
    (D : ℤ) (hshort : ∀ i k, ‖b i k‖ ≤ (D : ℝ))
    (pair : ∀ i, A i →ₗ[ℚ] A i →ₗ[ℚ] ℚ)
    (hint : ∀ i (x y : R i), ∃ z : ℤ, pair i (f i x) (f i y) = (z : ℚ))
    (hcauchy : ∀ i (x y : A i), |(pair i x y : ℝ)| ≤ ‖x‖ * ‖y‖)
    (hdef : ∀ i (x : A i), pair i x x = 0 → x = 0) :
    ∃ s : Set ι, s.Finite ∧ ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j) := by
  classical
  choose preimage hpreimage using hb
  choose integral hintegral using hint
  let gram (i : ι) : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun k l => integral i (preimage i k) (preimage i l)
  let triple (i : ι) (j k l : Fin n) :=
    integral i (preimage i l) (preimage i j * preimage i k)
  have hgram (i : ι) (k l : Fin n) : pair i (b i k) (b i l) = (gram i k l : ℚ) := by
    simpa only [gram, Matrix.of_apply, hpreimage] using
      hintegral i (preimage i k) (preimage i l)
  have htriple (i : ι) (j k l : Fin n) :
      pair i (b i l) (b i j * b i k) = (triple i j k l : ℚ) := by
    simpa only [triple, map_mul, hpreimage] using
      hintegral i (preimage i l) (preimage i j * preimage i k)
  have hprod (i : ι) (j k : Fin n) : ‖b i j‖ * ‖b i k‖ ≤ (D : ℝ) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (hshort i j) (hshort i k) (norm_nonneg _)
      ((norm_nonneg _).trans (hshort i j))
  refine finite_ring_representatives_of_integral_pairings R A b f hinj
    (fun i k => ⟨preimage i k, hpreimage i k⟩)
    (fun i k => pair i (b i k)) ?_ gram triple hgram htriple
    (fun i => trace_gram_det_ne_zero (b i) (pair i) (hdef i) (gram i) (hgram i))
    (D ^ 2) (D ^ 3) ?_ ?_
  · intro i x k
    refine ⟨integral i (preimage i k) x, ?_⟩
    simpa only [hpreimage] using hintegral i (preimage i k) x
  · intro i k l
    have h := (hcauchy i (b i k) (b i l)).trans (hprod i k l)
    rw [hgram] at h
    exact_mod_cast h
  · intro i j k l
    have h : |(pair i (b i l) (b i j * b i k) : ℝ)| ≤ (D : ℝ) ^ 3 := by
      rw [pow_succ, mul_comm ((D : ℝ) ^ 2)]
      exact (hcauchy i _ _).trans (mul_le_mul (hshort i l)
        ((norm_mul_le _ _).trans (hprod i j k)) (norm_nonneg _)
        ((norm_nonneg _).trans (hshort i l)))
    rw [htriple] at h
    exact_mod_cast h

end Q473.Polar
