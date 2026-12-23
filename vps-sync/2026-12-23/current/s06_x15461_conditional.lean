import Mathlib

namespace Q473.CE74.Order15461
open Module
variable {ι M : Type*} [AddCommGroup M]
    (b : Basis ι ℤ M) (m : M →ₗ[ℤ] M →ₗ[ℤ] M)
private def rightMul (z : M) : M →ₗ[ℤ] M :=
  { toFun := fun x => m x z
    map_add' := by intro x y; simp only [map_add, LinearMap.add_apply]
    map_smul' := by
      intro n x
      let f : M →+ M :=
        { toFun := fun a => m a z
          map_zero' := by simp only [map_zero, LinearMap.zero_apply]
          map_add' := by intro a c; simp only [map_add, LinearMap.add_apply] }
      change f (n • x) = n • f x
      simp only [map_zsmul] }

include b

theorem assoc_test :
    (∀ x y z, m (m x y) z = m x (m y z)) ↔
    ∀ i j k, m (m (b i) (b j)) (b k) = m (b i) (m (b j) (b k)) := by
  refine ⟨fun h i j k => h _ _ _, fun h => ?_⟩
  have hz (i j : ι) : m (m (b i) (b j)) = (m (b i)).comp (m (b j)) :=
    b.ext (h i j)
  have hy (i : ι) (z : M) :
      (rightMul m z).comp (m (b i)) = (m (b i)).comp (rightMul m z) :=
    b.ext (fun j => DFunLike.congr_fun (hz i j) z)
  intro x y z
  have hx : (rightMul m z).comp (rightMul m y) = rightMul m (m y z) :=
    b.ext (fun i => DFunLike.congr_fun (hy i z) y)
  exact DFunLike.congr_fun hx x

theorem unit_test :
    (∃ e, ∀ x, m e x = x ∧ m x e = x) ↔
    ∃ c : ι →₀ ℤ, ∀ i, m (b.repr.symm c) (b i) = b i ∧
      m (b i) (b.repr.symm c) = b i := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨b.repr e, fun i => by simpa using he (b i)⟩
  · rintro ⟨c, hc⟩
    let e := b.repr.symm c
    have hl : m e = LinearMap.id := b.ext (fun i => (hc i).1)
    have hr : rightMul m e = LinearMap.id := b.ext (fun i => (hc i).2)
    exact ⟨e, fun x => ⟨DFunLike.congr_fun hl x, DFunLike.congr_fun hr x⟩⟩

omit b in
theorem zero_case [Subsingleton M] :
    (∀ x y z, m (m x y) z = m x (m y z)) ∧ (∀ x, m 0 x = x ∧ m x 0 = x) :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

omit b in
theorem trace_test {A : Type*} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]
    [Fintype ι] [DecidableEq ι] (v : Basis ι ℚ A)
    (hd : (LinearMap.BilinForm.toMatrix v
      (LinearMap.compr₂ (Algebra.lmul ℚ A).toLinearMap
        ((LinearMap.trace ℚ A).comp (Algebra.lmul ℚ A).toLinearMap))).det ≠ 0) :
    Ring.jacobson A = ⊥ := by
  haveI : IsArtinianRing A := isArtinian_of_tower ℚ inferInstance
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson A
  apply le_bot_iff.mp
  intro x hx
  change x = 0
  apply ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero v).mpr hd).2 x
  intro y
  have hy : y * x ∈ Ring.jacobson A := (Ring.jacobson A).mul_mem_left y hx
  have nil : IsNilpotent (y * x) := by
    refine ⟨n, ?_⟩
    have hp := Ideal.pow_mem_pow hy n
    rw [hn] at hp
    exact hp
  exact (LinearMap.isNilpotent_trace_of_isNilpotent (nil.map (Algebra.lmul ℚ A))).eq_zero

end Q473.CE74.Order15461
