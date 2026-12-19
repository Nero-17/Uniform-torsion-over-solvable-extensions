import Q473.PolarBridge.MatrixEquiv
import Q473.PolarBridge.Restriction

/-! Transport an integral polarized isomorphism to the rational endomorphism
space, retaining both its integral lattice and its metric. -/

namespace Q473.PolarBridge

open Matrix Q473.Polar

section Mapping

variable {R A : Type*} [Ring R] [Ring A] (f : R →+* A)

private abbrev mapBlock :
    Matrix (Fin 2) (Fin 2) R →+* Matrix (Fin 2) (Fin 2) A := f.mapMatrix

private theorem mapBlock_scalarFactor (a c b : ℤ) :
    mapBlock f (scalarFactor R a c b) = scalarFactor A a c b := by
  apply Matrix.ext
  intro i j
  change f (scalarFactor R a c b i j) = _
  fin_cases i <;> fin_cases j <;> simp [scalarFactor]

private theorem mapBlock_shearNumerator (N : ℤ) (Z : R) :
    mapBlock f (shearNumerator N Z) = shearNumerator N (f Z) := by
  apply Matrix.ext
  intro i j
  change f (shearNumerator N Z i j) = _
  fin_cases i <;> fin_cases j <;> simp [shearNumerator]

private theorem mapBlock_numerator (p a c : ℤ) (Z : R) :
    mapBlock f (polarNumerator p a c Z) = polarNumerator p a c (f Z) := by
  unfold polarNumerator
  rw [map_mul, mapBlock_scalarFactor, mapBlock_shearNumerator]

variable [StarRing R] [StarRing A] (hf : ∀ x, f (star x) = star (f x))

include hf in
private theorem mapBlock_star (M : Matrix (Fin 2) (Fin 2) R) :
    mapBlock f (star M) = star (mapBlock f M) := by
  apply Matrix.ext
  intro i j
  exact hf (M j i)

include hf in
private theorem mapBlock_skew (z : R) : mapBlock f (skewBlock z) = skewBlock (f z) := by
  apply Matrix.ext
  intro i j
  change f (skewBlock z i j) = _
  fin_cases i <;> fin_cases j <;> simp [skewBlock, hf]

include hf in
private theorem mapBlock_gram (p a c : ℤ) (z : R)
    (H : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R))
    (h : star (polarNumerator p a c (skewBlock z)) * polarNumerator p a c (skewBlock z) =
      (p ^ 2) • H) :
    star (polarNumerator p a c (skewBlock (f z))) * polarNumerator p a c (skewBlock (f z)) =
      (p ^ 2) • mapBlock (mapBlock f) H := by
  have e := congrArg (mapBlock (mapBlock f)) h
  rw [map_mul, mapBlock_star _ (mapBlock_star f hf), mapBlock_numerator,
    mapBlock_skew f hf, map_zsmul] at e
  exact e

end Mapping

variable {ι R A : Type*} [Fintype ι] [DecidableEq ι] [Ring R] [StarRing R]
  [NormedRing A] [Algebra ℚ A] [StarRing A] {P : ℕ}

/-- The isomorphism and its inverse start in the integral ring. Their
entrywise images preserve the image lattice and the pulled-back norms. -/
theorem integral_four_isometry (f : R →+* A) (hf : ∀ x, f (star x) = star (f x))
    (ρ : A →+* Matrix ι ι ℝ) (hρ : ∀ v, ρ (star v) = (ρ v)ᵀ)
    (hn : ∀ v, trace ((ρ v)ᵀ * ρ v) = ‖v‖ ^ 2)
    (z : R) (s t : PolarPrime P)
    (Hs Ht F G : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R))
    (hs : star (polarNumerator (s.p : ℤ) s.a s.c (skewBlock z)) *
          polarNumerator (s.p : ℤ) s.a s.c (skewBlock z) = ((s.p : ℤ) ^ 2) • Hs)
    (ht : star (polarNumerator (t.p : ℤ) t.a t.c (skewBlock z)) *
          polarNumerator (t.p : ℤ) t.a t.c (skewBlock z) = ((t.p : ℤ) ^ 2) • Ht)
    (hFG : F * G = 1) (hGF : G * F = 1) (heq : star F * Ht * F = Hs) :
    ∃ e : (Fin 4 → A) ≃ₗ[ℚ] (Fin 4 → A),
      (∀ x, e x ∈ fourthLattice f.toAddMonoidHom.range ↔ x ∈ fourthLattice f.toAddMonoidHom.range) ∧
      (∀ x, ∑ k, ‖fourT (ringShear f z) t (e x) k‖ ^ 2 =
        ∑ k, ‖fourT (ringShear f z) s x k‖ ^ 2) := by
  have hFG' := congrArg (mapBlock (mapBlock f)) hFG
  have hGF' := congrArg (mapBlock (mapBlock f)) hGF
  rw [map_mul, map_one] at hFG' hGF'
  have heq' := congrArg (mapBlock (mapBlock f)) heq
  rw [map_mul, map_mul, mapBlock_star _ (mapBlock_star f hf)] at heq'
  have hmul : ∀ x ∈ f.toAddMonoidHom.range, ∀ y ∈ f.toAddMonoidHom.range,
      x * y ∈ f.toAddMonoidHom.range := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x * y, map_mul f x y⟩
  refine ⟨fourActionEquiv _ _ hFG' hGF',
    fourActionEquiv_mem _ _ hFG' hGF' f.toAddMonoidHom.range hmul
      (fun i j a b => ⟨F i j a b, rfl⟩) (fun i j a b => ⟨G i j a b, rfl⟩), ?_⟩
  have hZ : ∀ u, ringShear f z u = (f z * u.2, -star (f z) * u.1) := by
    intro u
    change (f z * u.2, -f (star z) * u.1) = _
    rw [hf]
  exact fourT_gram_isometry ρ hρ hn s t (f z) (ringShear f z) hZ _ _ _
    (mapBlock_gram f hf _ _ _ z Hs hs) (mapBlock_gram f hf _ _ _ z Ht ht)
    heq' _ (fourActionEquiv_apply _ _ hFG' hGF')

end Q473.PolarBridge
