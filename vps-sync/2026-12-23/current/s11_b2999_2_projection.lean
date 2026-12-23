import Mathlib
namespace Q473.Projection2999

theorem equivariant_projection {R M G : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Group G] (ρ : G →* (M ≃ₗ[R] M)) (U V : Submodule R M)
    (hc : IsCompl U V) (hu : ∀ g, ∀ x ∈ U, ρ g x ∈ U)
    (hv : ∀ g, ∀ x ∈ V, ρ g x ∈ V) :
    ∃ P : Module.End R M, P.comp P = P ∧ LinearMap.range P = U ∧
      LinearMap.ker P = V ∧ ∀ g x, P (ρ g x) = ρ g (P x) := by
  have decomp : ∀ x : M, ∃ y ∈ U, x - y ∈ V := by
    intro x
    have hx : x ∈ U ⊔ V := by rw [hc.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨a, ha, by simpa using hb⟩
  choose f hf hr using decomp
  have uniq (x y : M) (hy : y ∈ U) (hxy : x - y ∈ V) : f x = y := by
    apply sub_eq_zero.mp
    have h : f x - y ∈ U ⊓ V :=
      ⟨U.sub_mem (hf x) hy, by
        rw [show f x - y = (x - y) - (x - f x) by abel]
        exact V.sub_mem hxy (hr x)⟩
    rw [hc.inf_eq_bot] at h
    exact h
  let P : Module.End R M := {
    toFun := f
    map_add' := fun x y => uniq _ _ (U.add_mem (hf x) (hf y)) (by
      rw [show x + y - (f x + f y) = (x - f x) + (y - f y) by abel]
      exact V.add_mem (hr x) (hr y))
    map_smul' := fun c x => uniq _ _ (U.smul_mem c (hf x)) (by
      change c • x - c • f x ∈ V
      rw [← smul_sub]
      exact V.smul_mem c (hr x)) }
  have fixU (x : M) (hx : x ∈ U) : P x = x :=
    uniq x x hx (by rw [sub_self]; exact V.zero_mem)
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · ext x
    exact fixU (P x) (hf x)
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact hf x
    · intro x hx
      exact ⟨x,fixU x hx⟩
  · ext x
    change f x = 0 ↔ x ∈ V
    constructor
    · intro h
      simpa only [h, sub_zero] using hr x
    · intro h
      exact uniq x 0 U.zero_mem (by simpa using h)
  · intro g x
    apply uniq (ρ g x) (ρ g (f x)) (hu g _ (hf x))
    rw [← map_sub]
    exact hv g _ (hr x)

end Q473.Projection2999
