import Mathlib

namespace Q473.Audit.W07

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def riemannMetric (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun x := (E x).comp J
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

theorem symmetric_positive (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V)
    (alt : ∀ x, E x x = 0) (complex : ∀ x, J (J x) = -x)
    (compatible : ∀ x y, E (J x) (J y) = E x y)
    (positive : ∀ x : V, x ≠ 0 → 0 < E x (J x)) :
    (∀ x y, riemannMetric E J x y = riemannMetric E J y x) ∧
    ∀ x : V, x ≠ 0 → 0 < riemannMetric E J x x := by
  refine ⟨?_, positive⟩
  intro x y
  change E x (J y) = E y (J x)
  have h := alt (x + J y)
  simp only [map_add, LinearMap.add_apply, alt] at h
  have k := compatible y (J x)
  rw [complex, map_neg] at k
  linarith

theorem extend_form_from_lattice (Λ : AddSubgroup V)
    (spans : Submodule.span ℝ (Λ : Set V) = ⊤)
    (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (F : V →ₗ[ℝ] V)
    (preserves : ∀ x y : Λ, E (F x) (F y) = E x y) :
    ∀ x y, E (F x) (F y) = E x y := by
  have extend (f g : V →ₗ[ℝ] ℝ) (h : ∀ x : Λ, f x = g x) : f = g := by
    apply LinearMap.ext
    intro x
    have hx : x ∈ Submodule.span ℝ (Λ : Set V) := by rw [spans]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact h ⟨x, hx⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, map_smul, hx]
  have right (x : Λ) : (E (F x)).comp F = E x :=
    extend _ _ (preserves x)
  intro x y
  have h : (E.flip (F y)).comp F = E.flip y := by
    apply extend
    intro z
    exact DFunLike.congr_fun (right z) y
  exact DFunLike.congr_fun h x

theorem lattice_metric (Λ : AddSubgroup V)
    (spans : Submodule.span ℝ (Λ : Set V) = ⊤)
    (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J F : V →ₗ[ℝ] V)
    (f : Λ ≃+ Λ) (lift : ∀ x : Λ, (f x : V) = F x)
    (polar : ∀ x y : Λ, E (f x) (f y) = E x y)
    (holomorphic : ∀ y, F (J y) = J (F y)) :
    ∀ x y : Λ, riemannMetric E J (f x) (f y) = riemannMetric E J x y := by
  have h := extend_form_from_lattice Λ spans E F (by
    intro x y
    rw [← lift x, ← lift y]
    exact polar x y)
  intro x y
  change E (f x) (J (f y)) = E x (J y)
  rw [lift x, lift y, ← holomorphic, h]

theorem complex_lift_commutes {W : Type*} [AddCommGroup W] [Module ℂ W]
    (F : W →ₗ[ℂ] W) (x : W) :
    F (Complex.I • x) = Complex.I • F x :=
  F.map_smul _ _

end Q473.Audit.W07
