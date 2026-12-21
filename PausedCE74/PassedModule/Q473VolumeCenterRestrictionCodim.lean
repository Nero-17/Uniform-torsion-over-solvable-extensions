import Q473VolumeMarkedBranchCodim
import Q473VolumeCenterMarkedRank
open Filter Module Polynomial
namespace Q473Plus.Cad

theorem volume_center_restriction_codim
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
    (V : ↥(Finset.univ.filter mark) → ℕ → ℕ → Type)
    [∀ i j k, AddCommGroup (V i j k)] [∀ i j k, Module ℂ (V i j k)]
    [∀ i j k, FiniteDimensional ℂ (V i j k)]
    (res : ∀ k (i : ↥(Finset.univ.filter mark)), A k →ₗ[ℂ] V i (e i.val) k)
    (restriction : ∀ k, A k →ₗ[ℂ] (∀ i : ↥(Finset.univ.filter mark), V i (e i.val) k))
    (component : ∀ k u i, restriction k u i = res k i u)
    (empty : ∀ i, ∀ᶠ k in atTop, finrank ℂ (V i 0 k) = 0)
    (err : ↥(Finset.univ.filter mark) → ℕ → Polynomial ℝ)
    (low : ∀ i : ↥(Finset.univ.filter mark), ∀ j < e i.val, (err i j).degree < (r : WithBot ℕ))
    (jump : ∀ i : ↥(Finset.univ.filter mark), ∀ j < e i.val, ∀ᶠ k in atTop,
      (finrank ℂ (V i (j+1) k) : ℝ) - (finrank ℂ (V i j k) : ℝ) =
        (finrank K (U i.val) : ℝ) * q.eval (m k : ℝ) + (err i j).eval (m k : ℝ)) :
    ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (LinearMap.range (restriction k)) : ℝ) ≤
        ((Finset.univ.filter fun s : S => mark (center s).1).card : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ) := by
  classical
  have mass := volume_center_marked_rank basis generic closed evaluation e center chart mark
  rw [← Finset.sum_filter] at mass
  obtain ⟨E, hE, hs⟩ := volume_marked_branch_codim (Finset.univ.filter mark) r q m e
    (fun i => finrank K (U i)) A V res empty err low jump
  refine ⟨E, hE, ?_⟩
  filter_upwards [hs] with k hk
  have eq : restriction k = LinearMap.pi (res k) := by
    apply LinearMap.ext
    intro u
    funext i
    exact component k u i
  have h := congrArg (fun n : ℕ => (n : ℝ)) (restriction k).finrank_range_add_finrank_ker
  rw [Nat.cast_add] at h
  rw [← eq] at hk
  rw [mass]
  linarith only [h, hk]

#print axioms volume_center_restriction_codim
end Q473Plus.Cad
