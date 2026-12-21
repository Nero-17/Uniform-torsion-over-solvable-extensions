import FieldCover12

namespace Q473Plus.Lie.Primes
open Matrix
variable {N J T : Type} [Fintype N] [DecidableEq N] [AddCommGroup T]

theorem fieldOrig_matrix12 {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (D : Module.Basis N ℤ T) (B : Module.Basis N K W)
    (i : T →ₗ[ℤ] W) (base : ∀ a, i (D a) = B a)
    (u : Module.End ℤ T) (v : Module.End K W)
    (act : ∀ x, v (i x) = i (u x)) :
    LinearMap.toMatrix B B v =
      (LinearMap.toMatrix D D u).map (Int.castRingHom K) := by
  ext a b
  rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
  rw [← base b, act]
  have expand : i (u (D b)) = ∑ s, D.repr (u (D b)) s • B s := by
    simpa only [map_sum, map_smul, base] using
      (congrArg i (D.sum_repr (u (D b)))).symm
  rw [expand]
  change B.coord a (∑ s, D.repr (u (D b)) s • B s) = _
  rw [map_sum]
  simp [map_zsmul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, zsmul_eq_mul]

theorem fieldOrig12 {F R V W : Type} [Field F] [CharZero F] [Fintype J]
    [AddCommGroup R] [Module F R] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module ℂ W]
    (D : Module.Basis N ℤ T) (U : J → Module.End ℤ T)
    (ρ : R →ₗ[F] Module.End F V) (b : Module.Basis J F R)
    (B C : Module.Basis N F V) (i : T →ₗ[ℤ] V) (base : ∀ a, i (D a) = B a)
    (act : ∀ s x, ρ (b s) (i x) = i (U s x))
    (B' : Module.Basis N ℂ W) (j : T →ₗ[ℤ] W) (base' : ∀ a, j (D a) = B' a)
    (τ : J → Module.End ℂ W) (act' : ∀ s x, τ s (j x) = j (U s x))
    (E : Subalgebra ℂ (Matrix N N ℂ))
    (geom : ∀ s, LinearMap.toMatrix B' B' (τ s) ∈ E) :
    let P := LinearMap.toMatrix B C (LinearMap.id : V →ₗ[F] V)
    let Q := LinearMap.toMatrix C B (LinearMap.id : V →ₗ[F] V)
    let A := Set.range (fun x => LinearMap.toMatrix C C (ρ x))
    Q * P = 1 ∧
    (∀ z ∈ A, ∃ c : J → F,
      Q * z * P = ∑ s, c s • (LinearMap.toMatrix D D (U s)).map (Int.castRingHom F)) ∧
    ∃ (L : Type) (_ : Field L) (f : ℂ →+* L) (j : F →+* L),
      Function.Injective j ∧
      (∀ a : ℚ, j (algebraMap ℚ F a) = f (algebraMap ℚ ℂ a)) ∧
      ∀ z ∈ A, j.mapMatrix (Q * z * P) ∈
        Submodule.span L (f.mapMatrix '' (E : Set (Matrix N N ℂ))) := by
  refine fieldCover12 ρ b B C (fun s => LinearMap.toMatrix D D (U s))
    (fun s => fieldOrig_matrix12 D B i base (U s) (ρ (b s)) (act s)) E ?_
  intro s
  rw [← fieldOrig_matrix12 D B' j base' (U s) (τ s) (act' s)]
  exact geom s

end Q473Plus.Lie.Primes

