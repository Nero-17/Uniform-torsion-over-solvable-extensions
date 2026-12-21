import Q473VolumeCenterRestrictionCodim
import Q473VolumeGermDefect
import Q473VolumeImageTransition
open Filter Module Polynomial
namespace Q473Plus.Cad

theorem volume_center_image_defect
    {S C R K : Type} [Fintype S] [Fintype C] [CommRing R] [Field K]
    [Algebra R K] [Algebra R ℂ]
    {M U D I : C → Type} [∀ c, AddCommGroup (M c)] [∀ c, Module R (M c)]
    [∀ c, AddCommGroup (U c)] [∀ c, Module K (U c)]
    [∀ c, CommRing (D c)] [∀ c, Algebra ℂ (D c)]
    [∀ c, Fintype (D c →ₐ[ℂ] ℂ)] [∀ c, Fintype (I c)]
    (basis : ∀ c, Module.Basis (I c) R (M c))
    (generic : ∀ c, TensorProduct R K (M c) ≃ₗ[K] U c)
    (closed : ∀ c, TensorProduct R ℂ (M c) ≃ₗ[ℂ] D c)
    (evaluation : ∀ c, D c ≃ₐ[ℂ] ((D c →ₐ[ℂ] ℂ) → ℂ))
    (e : C → ℕ) (center : S → Σ c, (D c →ₐ[ℂ] ℂ))
    (chart : ∀ c (p : D c →ₐ[ℂ] ℂ), Fin (e c) ≃ {s // center s = ⟨c,p⟩})
    (mark : C → Prop) [DecidablePred mark]
    (r : ℕ) (q : Polynomial ℝ) (m : ℕ → ℕ)
    (A : ℕ → Type) [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, FiniteDimensional ℂ (A k)]
    (W : ↥(Finset.univ.filter mark) → ℕ → ℕ → Type)
    [∀ i j k, AddCommGroup (W i j k)] [∀ i j k, Module ℂ (W i j k)]
    (ρ : ∀ i j k, A k →ₗ[ℂ] W i j k)
    (nest : ∀ i j k, LinearMap.ker (ρ i (j+1) k) ≤ LinearMap.ker (ρ i j k))
    (zero : ∀ i, ∀ᶠ k in atTop, ρ i 0 k = 0)
    (restriction : ∀ k, A k →ₗ[ℂ]
      (∀ i : ↥(Finset.univ.filter mark), ↥(LinearMap.range (ρ i (e i.val) k))))
    (component : ∀ k u i, restriction k u i = (ρ i (e i.val) k).rangeRestrict u)
    (H : ℕ → Type) [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
    [∀ k, FiniteDimensional ℂ (H k)]
    (base : ∀ᶠ k in atTop, (finrank ℂ (H k) : ℝ) = q.eval (m k : ℝ))
    (principal : ∀ (i : ↥(Finset.univ.filter mark)) j k,
      LinearMap.ker (volumeImageTransition (ρ i j k) (ρ i (j+1) k) (nest i j k))
        →ₗ[ℂ] (Fin (finrank K (U i.val)) → H k))
    (errK errC : ↥(Finset.univ.filter mark) → ℕ → Polynomial ℝ)
    (low : ∀ i : ↥(Finset.univ.filter mark), ∀ j < e i.val,
      (errK i j).degree < (r : WithBot ℕ) ∧ (errC i j).degree < (r : WithBot ℕ))
    (defect : ∀ i : ↥(Finset.univ.filter mark), ∀ j < e i.val, ∀ᶠ k in atTop,
      (finrank ℂ (LinearMap.ker (principal i j k)) : ℝ) = (errK i j).eval (m k : ℝ) ∧
      (finrank ℂ ((Fin (finrank K (U i.val)) → H k) ⧸ LinearMap.range (principal i j k)) : ℝ) =
        (errC i j).eval (m k : ℝ)) :
    ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (LinearMap.range (restriction k)) : ℝ) ≤
        ((Finset.univ.filter fun s : S => mark (center s).1).card : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ) := by
  refine volume_center_restriction_codim basis generic closed evaluation e center chart mark
    r q m A (fun i j k => ↥(LinearMap.range (ρ i j k)))
    (fun k i => (ρ i (e i.val) k).rangeRestrict) restriction component ?_
    (fun i j => errK i j - errC i j) ?_ ?_
  · intro i
    filter_upwards [zero i] with k hk
    rw [hk]
    simp
  · intro i j hj
    exact volumeGermDefect_degree r _ _ (low i j hj).1 (low i j hj).2
  · intro i j hj
    filter_upwards [base, defect i j hj] with k hb hd
    exact volumeGermDefectJump _
      (volumeImageTransition_onto (ρ i j k) (ρ i (j+1) k) (nest i j k))
      (finrank K (U i.val)) (principal i j k) (m k) q (errK i j) (errC i j)
      hb hd.1 hd.2

#print axioms volume_center_image_defect
end Q473Plus.Cad
