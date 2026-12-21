import CadFrameTowerLevels

namespace Q473Plus.Cad
open Q473.ITateProd
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem frame_dense_rigid2970
    {W : Type} [AddCommGroup W] [TopologicalSpace W] {g : ℕ}
    (e : (Fin (2*g) → ZMod 3) ≃+ ↥(division W 3))
    (a : AddAut W) (finite : IsOfFinOrder a)
    (fixed : ∀ i, a (e i).val = (e i).val)
    (sur : Function.Surjective (fun x : W => (3 : ℕ) • x))
    (closed : IsClosed {x : W | a x = x})
    (dense : Dense (⋃ n : ℕ, (division W (3 ^ n) : Set W))) :
    a = 1 := by
  have sub : (⋃ n : ℕ, (division W (3 ^ n) : Set W)) ⊆ {x : W | a x = x} := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact frame_fixed_all_three_levels2970 e a finite fixed sur n ⟨x, hn⟩
  apply DFunLike.ext
  intro x
  exact closure_minimal sub closed (dense x)

end Q473Plus.Cad
