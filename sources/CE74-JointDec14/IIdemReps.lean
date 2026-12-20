import IIdemCode
import IIdemNak

namespace Q473Plus.Cad

theorem idem_reps {R W G X : Type*} [CommRing R] [AddCommGroup W]
    [Module R W] [Module.Finite R W] [Group G]
    (J : Ideal R) [Finite (R ⧸ J)] (hJ : J ≤ Ideal.jacobson ⊥)
    (τ : G →* (W ≃ₗ[R] W)) (F : X → W →ₗ[R] W)
    (hF : ∀ x w, F x (F x w) = F x w)
    (hc : ∀ x g w, F x (τ g w) = τ g (F x w)) :
    ∃ s : Set X, s.Finite ∧ ∀ x, ∃ y ∈ s, ∃ u : W ≃ₗ[R] W,
      (∀ w, u (F x w) = F y (u w)) ∧ (∀ g w, u (τ g w) = τ g (u w)) := by
  obtain ⟨s, hs, h⟩ := idem_code J F
  refine ⟨s, hs, ?_⟩
  intro x
  obtain ⟨y, hy, hxy⟩ := h x
  let f : W →ₗ[R] W :=
    LinearMap.id + (F x - F y).comp (LinearMap.id - F x - F x)
  have hf : Function.Surjective f := by
    apply idem_surj J hJ
    intro w
    change w + (F x (w - F x w - F x w) - F y (w - F x w - F x w)) - w ∈ _
    rw [add_sub_cancel_left]
    exact hxy _
  have hb : Function.Bijective f :=
    OrzechProperty.bijective_of_surjective_of_injective
      (LinearMap.id : W →ₗ[R] W) f (fun _ _ h => h) hf
  refine ⟨y, hy, LinearEquiv.ofBijective f hb, ?_, ?_⟩
  · intro w
    change f (F x w) = F y (f w)
    simp only [f, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply, map_add, map_sub, hF]
    abel
  · intro g w
    change f (τ g w) = τ g (f w)
    simp only [f, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply, map_add, map_sub, hc]

end Q473Plus.Cad
