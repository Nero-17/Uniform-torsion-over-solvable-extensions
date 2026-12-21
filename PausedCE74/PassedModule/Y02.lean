import X01
import CadFrameTowerRigid

namespace Q473.Audit.Y02
open Q473Plus.Cad Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
open Q473.Variety Q473.ITateProd

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [DiscreteTopology Λ]

theorem equivariant_polar_collision {ι : Type*} [Finite ι] {G : Type} [Group G]
    (b : Module.Basis ι ℤ Λ)
    (spans : Submodule.span ℝ (Λ : Set V) = ⊤)
    (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V)
    (norm_sq : ∀ x : V, ‖x‖ ^ 2 = W07.riemannMetric E J x x)
    (ρ : G →* (Λ ≃ₗ[ℤ] Λ)) (faithful : Function.Injective ρ)
    (F : G → V →ₗ[ℝ] V)
    (lift : ∀ g (x : Λ), (ρ g x : V) = F g x)
    (polar : ∀ g (x y : Λ), E (ρ g x) (ρ g y) = E x y)
    (holomorphic : ∀ g y, F g (J y) = J (F g y))
    {K : Type} [Field K] {X : AbelianVariety K} {g : ℕ}
    (frame : (Fin (2*g) → ZMod 3) ≃+ ↥(division X.Points 3))
    (action : G →* AddAut X.Points)
    (detect : Function.Injective ((frameTowerHom2970 ℤ).comp action))
    (f : X.Points ≃+ X.Points)
    (realize : ∀ σ : Field.absoluteGaloisGroup K, ∃ h : G, ∀ x : X.Points,
      action h x = f.symm (σ • f (σ⁻¹ • x)))
    (fixed : ∀ (σ : Field.absoluteGaloisGroup K) (t : ↥(division X.Points 3)),
      f.symm (σ • f (σ⁻¹ • t.val)) = t.val) :
    ∀ (σ : Field.absoluteGaloisGroup K) (x : X.Points), f (σ • x) = σ • f x := by
  letI : Finite G := (X01.finite_order_of_polar_action Λ b spans E J norm_sq
    ρ faithful F lift polar holomorphic).1
  intro σ x
  obtain ⟨h, hh⟩ := realize σ
  have trivial : h = 1 := polarized_frame_kernel2970 frame action detect h
    (fun i => (hh (frame i).val).trans (fixed σ (frame i)))
  have eq := hh (σ • x)
  rw [trivial, map_one, inv_smul_smul] at eq
  exact (congrArg f eq).trans (f.apply_symm_apply _)

end Q473.Audit.Y02
