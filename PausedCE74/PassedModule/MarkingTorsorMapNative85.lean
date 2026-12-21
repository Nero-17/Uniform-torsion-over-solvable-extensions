import RegularFramePointNative85
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)

theorem marking_torsor_map85 {F P : Type} [Group F] [TopologicalSpace F] [DiscreteTopology F]
    (ρ : Γ →* F) (cont : Continuous ρ) (e : P ≃ F)
    (gal : Γ → P → P) (right : P → F → P)
    (hg : ∀ g p, e (gal g p) = ρ g * e p)
    (hr : ∀ p u, e (right p u) = e p * u) :
    ∃ φ : P → F → Ω,
      (∀ g p x, φ (gal g p) x = g (φ p x)) ∧
      (∀ p u x, φ (right p u) x = φ p (u * x)) ∧
      (∀ p u, (∀ x, φ p (x * u) = φ p x) → u = 1) ∧
      Function.Injective φ := by
  obtain ⟨v,desc,free⟩ := regular_frame_point85 ρ cont
  refine ⟨fun p x => v (e p * x),?_,?_,?_,?_⟩
  · intro g p x
    change v (e (gal g p) * x) = g (v (e p * x))
    rw [hg,mul_assoc,desc]
  · intro p u x
    change v (e (right p u) * x) = v (e p * (u * x))
    rw [hr,mul_assoc]
  · intro p u fixed
    apply free
    simpa only [← mul_assoc,mul_inv_cancel,one_mul] using fixed ((e p)⁻¹)
  · intro p q eq
    apply e.injective
    have h : v (e p * (e q)⁻¹) = v (e q * (e q)⁻¹) := congrFun eq ((e q)⁻¹)
    rw [mul_inv_cancel] at h
    exact mul_inv_eq_one.mp (free _ h)

#print axioms marking_torsor_map85
end Q473Plus.Lie.Grid.Model

