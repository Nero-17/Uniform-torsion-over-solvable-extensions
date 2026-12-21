import TateNative42Frames
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

theorem actualChange65 {K : Type} [Field K] (A : AbelianVariety K)
    {r : ℕ} (e f : (Fin r → ZMod 3) ≃+ ↥(division A.Points 3)) :
    ∃! u : Equiv.Perm (Fin r → ZMod 3), (∀ v, e (u v) = f v) ∧
      (∀ σ : Gal K, geo7Rep A f σ = u⁻¹ * geo7Rep A e σ * u) ∧
      (geo7Rep A f).range = (geo7Rep A e).range.map (MulAut.conj u⁻¹).toMonoidHom := by
  let u : Equiv.Perm (Fin r → ZMod 3) := (f.trans e.symm).toEquiv
  have h (v) : e (u v) = f v := e.apply_symm_apply _
  have conj (σ : Gal K) : geo7Rep A f σ = u⁻¹ * geo7Rep A e σ * u := by
    apply Equiv.ext
    intro v
    change geo7Rep A f σ v = u.symm (geo7Rep A e σ (u v))
    apply u.injective
    rw [Equiv.apply_symm_apply]
    change e.symm (f (f.symm (geo7Point A σ (f v)))) =
      e.symm (geo7Point A σ (e (e.symm (f v))))
    rw [f.apply_symm_apply, e.apply_symm_apply]
  refine ⟨u, ⟨h, conj, ?_⟩, ?_⟩
  · have eq (σ : Gal K) : MulAut.conj u⁻¹ (geo7Rep A e σ) = geo7Rep A f σ := by
      change u⁻¹ * geo7Rep A e σ * (u⁻¹)⁻¹ = _
      rw [inv_inv, conj]
    ext y
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨_, ⟨σ, rfl⟩, eq σ⟩
    · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨σ, (eq σ).symm⟩
  · intro t ht
    exact Equiv.ext fun v => e.injective ((ht.1 v).trans (h v).symm)

end Q473Plus.Effect.RankTables
