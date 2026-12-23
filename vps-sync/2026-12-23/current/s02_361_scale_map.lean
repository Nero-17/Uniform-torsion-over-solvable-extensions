import Mathlib

namespace Q473Plus.Scale361

variable {ι K : Type*} [Field K] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

noncomputable def scale (p : K) (hp : p ≠ 0) (d : ι → ℤ) :
    (∀ i, V i) ≃ₗ[K] (∀ i, V i) where
  toFun x i := (p ^ (-d i)) • x i
  invFun x i := (p ^ (-d i))⁻¹ • x i
  left_inv x := by
    funext i
    exact inv_smul_smul₀ (zpow_ne_zero _ hp) (x i)
  right_inv x := by
    funext i
    exact smul_inv_smul₀ (zpow_ne_zero _ hp) (x i)
  map_add' x y := by
    funext i
    exact smul_add _ (x i) (y i)
  map_smul' a x := by
    funext i
    exact smul_comm (p ^ (-d i)) a (x i)

theorem commute (p : K) (hp : p ≠ 0) (d : ι → ℤ)
    (T : ∀ i, V i →ₗ[K] V i) (x : ∀ i, V i) :
    scale p hp d (fun i => T i (x i)) =
      fun i => T i (scale p hp d x i) := by
  funext i
  exact (map_smul (T i) (p ^ (-d i)) (x i)).symm

theorem lattice {R : Type*} [CommRing R] [Algebra R K]
    [∀ i, Module R (V i)] [∀ i, IsScalarTower R K (V i)]
    (p : K) (hp : p ≠ 0) (d : ι → ℤ)
    (L : Submodule R (∀ i, V i)) (fg : L.FG)
    (full : Submodule.span K (L : Set (∀ i, V i)) = ⊤) :
    let e := scale (V := V) p hp d
    let M := L.map (e.toLinearMap.restrictScalars R)
    M.FG ∧ Submodule.span K (M : Set (∀ i, V i)) = ⊤ := by
  let e := scale (V := V) p hp d
  refine ⟨Submodule.FG.map _ fg, ?_⟩
  change Submodule.span K (e.toLinearMap '' (L : Set (∀ i, V i))) = ⊤
  rw [← Submodule.map_span, full, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.surjective

end Q473Plus.Scale361
