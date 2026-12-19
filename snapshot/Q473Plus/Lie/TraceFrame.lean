import Q473Plus.Lie.UnitsFrame
import Q473Plus.Lie.TraceGram
import Q473Plus.Effect.Swap
namespace Q473Plus.Lie.Nearby
open Matrix Primes Q473Plus.Effect.Swap
variable {p d a : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra ℚ_[p] L]
    {V F J : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field F] [Algebra V F] [IsFractionRing V F] [Fintype J] [DecidableEq J] {s : J → ℕ}

theorem trace_frame [CharZero F] {g : ℕ} (O : LocalIntegers p L) (S : Set (Mat d p)) (φ : O.V →+* V)
    (hp : (p : V) ≠ 0) (nonunit : ¬ IsUnit (p : V))
    (D : ∀ i, Fin (s i) → Fin (s i) → Matrix (Fin d) (Fin d) F)
    (z : ∀ i, Fin (s i))
    (mul : ∀ i u v w, D i u v * D i v w = D i u w)
    (off : ∀ i j, i ≠ j → ∀ u v w k, D i u v * D j w k = 0)
    (cross : ∀ i u v w k, v ≠ w → D i u v * D i w k = 0)
    (diag : (∑ i, ∑ u, D i u u) = 1)
    (nz : ∀ i u, D i u u ≠ 0)
    (G : Matrix (Σ i, Fin (s i) × Fin (s i)) (Σ i, Fin (s i) × Fin (s i)) V)
    (hd : G.det ∣ (p : V)^a)
    (x : (Σ i, Fin (s i) × Fin (s i)) → Matrix (Fin d) (Fin d) F)
    (hx : ∀ j, x j ∈ Submodule.span V (Set.range (unitsFamily D)))
    (hint : ∀ i k j, IsLocalization.IsInteger V (x i k j))
    (hg : ∀ i j, algebraMap V F (G i j) = Matrix.trace (x i * x j))

    (E : Subalgebra F (Matrix (Fin d) (Fin d) F))
    (he : ∀ t, x t ∈ E)
    (hspan : ∀ a ∈ E, ∃ c : (Σ i, Fin (s i) × Fin (s i)) → F, a = ∑ t, c t • x t)
    (cover : Submodule.span F (Set.range (unitsFamily D)) = E.toSubmodule)
    (R : Matrix (Fin d × Fin d) (Fin d × Fin d) F)
    (hR : ∀ i j a b, R (i,j) (a,b) = ∑ t, x t i a *
      (∑ k, (((algebraMap V F).mapMatrix G)⁻¹ t k) • x k) j b)
    (poly : swapPoly R (2*g) = 0)
    (mem : ∀ t : S, (t.val.map (φ.comp (algebraMap ℤ_[p] O.V))).map (algebraMap V F) ∈ E) :
    Nonempty (SplitFrame O S a) := by
  have hu : IsUnit ((algebraMap V F).mapMatrix G).det := by
    rw [← RingHom.map_det, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective V F)).mpr (ne_zero_of_dvd_ne_zero (pow_ne_zero a hp) hd)
  let H := (algebraMap V F).mapMatrix G
  have hb := traceBases_of_inverse E x he hspan H H⁻¹ hg
    (Matrix.nonsing_inv_mul H hu) (Matrix.mul_nonsing_inv H hu)
  have good : ∀ m : ℕ, 2 ≤ m → m ≤ 2*g → (m : F)^2 ≠ 1 := by
    intro m hm _
    exact_mod_cast (show m^2 ≠ 1 by nlinarith)
  apply units_frame O S φ hp nonunit D z mul off cross diag nz G hd x hx hint hg
  · intro u v h
    rw [cover] at h
    apply Matrix.ext
    intro i j
    by_contra hij
    apply no_rankOne_of_trace_tensor hb R hR (fixed_zero R g poly good) _ h
    refine ⟨⟨i,j,hij⟩,?_⟩
    intro k l a b
    simp only [vecMulVec,Matrix.of_apply]
    ring
  · intro t
    rw [cover]
    exact mem t
end Q473Plus.Lie.Nearby
