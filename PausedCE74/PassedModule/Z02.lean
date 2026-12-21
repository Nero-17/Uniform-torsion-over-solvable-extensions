import Y02
import Y11
import CadFrameTowerRigid

namespace Q473.Audit.Z02
open scoped Q473Plus.Effect.RankTables.PolarAutomorphism
open Q473Plus.Cad Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
open Q473.Variety Q473.ITateProd

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [DiscreteTopology Λ]

theorem difference_subgroup_descent {ι : Type*} [Finite ι] {K : Type} [Field K] {X : AbelianVariety K} (G : Subgroup (AddAut X.Points))
    (b : Module.Basis ι ℤ Λ)
    (spans : Submodule.span ℝ (Λ : Set V) = ⊤)
    (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V)
    (norm_sq : ∀ x : V, ‖x‖ ^ 2 = W07.riemannMetric E J x x)
    (ρ : G →* (Λ ≃ₗ[ℤ] Λ)) (faithful : Function.Injective ρ)
    (F : G → V →ₗ[ℝ] V)
    (lift : ∀ g (x : Λ), (ρ g x : V) = F g x)
    (polar : ∀ g (x y : Λ), E (ρ g x) (ρ g y) = E x y)
    (holomorphic : ∀ g y, F g (J y) = J (F g y))
    {g : ℕ}
    (frame : (Fin (2*g) → ZMod 3) ≃+ ↥(division X.Points 3))
    (detect : Function.Injective ((frameTowerHom2970 ℤ).comp G.subtype))
    (f : X.Points ≃+ X.Points)
    (conj : Field.absoluteGaloisGroup K → AddAut X.Points → AddAut X.Points)
    (act : ∀ σ a x, conj σ a x = σ • a (σ⁻¹ • x))
    (diff : ∀ σ, (show AddAut X.Points from (conj σ f).trans f.symm) ∈ G ∧
      ∀ t : ↥(division X.Points 3), ((conj σ f).trans f.symm) t.val = t.val) :
    ∀ (σ : Field.absoluteGaloisGroup K) (x : X.Points), f (σ • x) = σ • f x := by
  refine Y02.equivariant_polar_collision Λ b spans E J norm_sq ρ faithful F lift
    polar holomorphic frame G.subtype detect f ?_ ?_
  · intro σ
    refine ⟨⟨(conj σ f).trans f.symm, (diff σ).1⟩, ?_⟩
    intro x
    change f.symm (conj σ f x) = _
    rw [act]
  · intro σ t
    have h := (diff σ).2 t
    rw [AddEquiv.trans_apply, act] at h
    exact h

end Q473.Audit.Z02
