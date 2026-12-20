import Q473Plus.Effect.RightLattices

namespace Q473Plus.Effect.RankTables
open Matrix Module

theorem actions_ringHom_exists {k r : ℕ} {R : Type} [Ring R]
    (b : Basis (Fin k) ℤ R) (c : ProductTable k)
    (hc : ∀ i j, b i * b j = ∑ t, c i t j • b t)
    (u : Fin k → ℤ) (hu : ∑ i, u i • b i = 1)
    (Y : Actions k r)
    (hm : ∀ i j, Y i * Y j = ∑ t, c i t j • Y t)
    (ho : ∑ i, u i • Y i = 1) :
    ∃ f : R →+* Matrix (Fin r) (Fin r) ℤ, ∀ i, f (b i) = Y i := by
  let F : R →ₗ[ℤ] Matrix (Fin r) (Fin r) ℤ := b.constr ℤ Y
  have fb (i : Fin k) : F (b i) = Y i := by simp [F]
  have one : F 1 = 1 := by
    rw [← hu, map_sum]
    simpa only [map_smul, fb] using ho
  have left (i : Fin k) :
      F.comp (LinearMap.mulLeft ℤ (b i)) =
        (LinearMap.mulLeft ℤ (F (b i))).comp F := by
    apply b.ext
    intro j
    change F (b i * b j) = F (b i) * F (b j)
    rw [hc, map_sum, fb, fb, hm]
    simp only [map_smul, fb]
  have right (y : R) :
      F.comp (LinearMap.mulRight ℤ y) =
        (LinearMap.mulRight ℤ (F y)).comp F := by
    apply b.ext
    intro i
    exact DFunLike.congr_fun (left i) y
  exact ⟨{ F.toAddMonoidHom with
            map_one' := one
            map_mul' := fun x y => DFunLike.congr_fun (right y) x }, fb⟩

end Q473Plus.Effect.RankTables
