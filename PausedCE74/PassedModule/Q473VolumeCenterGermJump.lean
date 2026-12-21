import Q473VolumeCenterRestrictionCodim
import Q473VolumeThickJump
import Q473VolumeBranchGermKernel
open Filter Module Polynomial
namespace Q473Plus.Cad

theorem volume_germ_layer_jump {J C : Type} {F : J → Type}
    [∀ a, CommRing (F a)] [∀ a, Module ℂ (F a)]
    (L : Submodule ℂ (∀ a, F a)) (tag : J → Option C) (c : C)
    {W Z : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
    (t : W →ₗ[ℂ] Z) (onto : Function.Surjective t)
    (f : L →ₗ[ℂ] LinearMap.ker t) (surj : Function.Surjective f)
    (vanish : ∀ a : L, f a = 0 ↔ ∀ b : {b // tag b = some c},
      ∀ p : PrimeSpectrum (F b.val),
        algebraMap (F b.val) (Localization.AtPrime p.asIdeal) (a.val b.val) = 0) :
    (finrank ℂ W : ℝ) - (finrank ℂ Z : ℝ) =
      (finrank ℂ (LinearMap.range (volumeBranchRestriction L tag c)) : ℝ) := by
  have he := volumeBranchGermKernel_rank L tag c (LinearMap.ker f)
    (fun a => (LinearMap.mem_ker).trans (vanish a))
  rw [f.quotKerEquivRange.finrank_eq, LinearMap.range_eq_top.mpr surj, finrank_top] at he
  rw [volumeThickJump t onto, he]

theorem volume_center_germ_jump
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
    {J : Type} {F : J → Type} [∀ a, CommRing (F a)] [∀ a, Module ℂ (F a)]
    (L : ↥(Finset.univ.filter mark) → ℕ → ℕ → Submodule ℂ (∀ a, F a))
    (tag : J → Option C)
    (t : ∀ i j k, V i (j+1) k →ₗ[ℂ] V i j k)
    (f : ∀ i j k, L i j k →ₗ[ℂ] LinearMap.ker (t i j k))
    (geom : ∀ i : ↥(Finset.univ.filter mark), ∀ j < e i.val, ∀ᶠ k in atTop,
      Function.Surjective (t i j k) ∧ Function.Surjective (f i j k) ∧
      (∀ a : L i j k, f i j k a = 0 ↔ ∀ b : {b // tag b = some i.val},
        ∀ p : PrimeSpectrum (F b.val),
          algebraMap (F b.val) (Localization.AtPrime p.asIdeal) (a.val b.val) = 0) ∧
      (finrank ℂ (LinearMap.range (volumeBranchRestriction (L i j k) tag i.val)) : ℝ) =
        (finrank K (U i.val) : ℝ) * q.eval (m k : ℝ) + (err i j).eval (m k : ℝ)) :
    ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (LinearMap.range (restriction k)) : ℝ) ≤
        ((Finset.univ.filter fun s : S => mark (center s).1).card : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ) := by
  refine volume_center_restriction_codim basis generic closed evaluation e center chart mark
    r q m A V res restriction component empty err low ?_
  intro i j hj
  filter_upwards [geom i j hj] with k hk
  obtain ⟨ht, hf, hv, he⟩ := hk
  exact (volume_germ_layer_jump (L i j k) tag i.val (t i j k) ht (f i j k) hf hv).trans he

#print axioms volume_germ_layer_jump
#print axioms volume_center_germ_jump
end Q473Plus.Cad
