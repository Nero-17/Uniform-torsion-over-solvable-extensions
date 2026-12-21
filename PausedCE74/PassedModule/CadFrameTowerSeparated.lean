import CadFrameTowerOrder

namespace Q473Plus.Cad
open Q473.ITateProd
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

variable {R : Type*} [CommRing R] {W : Type} [AddCommGroup W] [Module R W]

theorem frameTower_cancel2970 (x : tower R 3 W) (h : (3 : ℕ) • x = 0) : x = 0 := by
  apply Subtype.ext
  funext n
  change x.val n = 0
  rw [← x.property.2 n]
  exact congrArg (fun z : tower R 3 W => z.val (n+1)) h

theorem frameTower_separated2970 (x : tower R 3 W)
    (h : ∀ k : ℕ, ∃ y, x = (3 ^ k : ℕ) • y) : x = 0 := by
  apply Subtype.ext
  funext n
  obtain ⟨y, hy⟩ := h n
  have hk := (level_kernel x n).mpr ⟨y, hy.symm⟩
  rw [AddMonoidHom.mem_ker] at hk
  exact congrArg Subtype.val hk

theorem frameTower_red2970 {g : ℕ}
    (e : (Fin (2*g) → ZMod 3) ≃+ ↥(division W 3))
    (a : W ≃+ W) (fixed : ∀ i, a (e i).val = (e i).val)
    (x : tower R 3 W) :
    ∃ y, frameTowerAut2970 a x = x + (3 : ℕ) • y := by
  obtain ⟨y, hy⟩ := frameTower_congruent_three2970 e a fixed x
  exact ⟨y, by rw [← hy]; abel⟩

end Q473Plus.Cad
