import K03
import TateGeo134

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
variable {K : Type} [Field K] {X : AbelianVariety K}

theorem division_scalar_factor_points (l : ℕ)
    (onto : Function.Surjective (fun x : X.Points => l • x))
    (f : GroundMap X X) (a : ℤ)
    (scalar : ∀ x : division X.Points l, f.pts x.val = a • x.val) :
    ∃ h : X.Points →+ X.Points,
      (∀ x, f.pts x = a • x + l • h x) ∧
      ∀ (σ : Field.absoluteGaloisGroup K) (x : X.Points), h (σ • x) = σ • h x := by
  classical
  choose pre hp using onto
  change ∀ b : X.Points, l • pre b = b at hp
  have lift : ∀ g : X.Points →+ X.Points, (∀ x, l • x = 0 → g x = 0) →
      ∃ h : X.Points →+ X.Points, ∀ x, h (l • x) = g x := by
    intro g hg
    have eq (x y : X.Points) (he : l • x = l • y) : g x = g y := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact hg _ (by rw [smul_sub, he, sub_self])
    refine ⟨{ toFun := fun x => g (pre x)
              map_zero' := (eq (pre 0) 0 (by simpa using hp 0)).trans (map_zero g)
              map_add' := fun x y =>
                (eq (pre (x + y)) (pre x + pre y)
                  (by rw [hp, smul_add, hp, hp])).trans (map_add g _ _) }, ?_⟩
    intro x
    exact eq _ _ (hp (l • x))
  obtain ⟨h, hh⟩ := Q473Plus.K03.scalar_mod_factor l lift f.pts a
    (fun x hx => scalar ⟨x, hx⟩)
  have formula (x : X.Points) : f.pts x = a • x + l • h x := by
    simpa using DFunLike.congr_fun hh x
  refine ⟨h, formula, ?_⟩
  intro σ x
  obtain ⟨y, rfl⟩ : ∃ y : X.Points, l • y = x := ⟨pre x, hp x⟩
  have he := f.equivariant σ y
  rw [formula, formula, smul_add, smul_comm σ a, smul_comm σ l] at he
  rw [smul_comm σ l, map_nsmul, map_nsmul, smul_comm σ l]
  exact add_left_cancel he

end Q473Plus.Effect.RankTables
