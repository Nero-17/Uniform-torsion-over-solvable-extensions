import Mathlib

namespace Q473Plus.CE74.D04

/-- Apply the integral separability tensor to an additive section. -/
theorem split {R L V J : Type*} [Ring R] [AddCommGroup L] [AddCommGroup V]
    [Module R L] [Module R V] [Fintype J]
    (p : L →ₗ[R] V) (t : V →+ L) (ht : ∀ v, p (t v) = v)
    (b dual : J → R) (Δ : ℕ)
    (prod : ∑ j, b j * dual j = (Δ : R))
    (central : ∀ (r : R) (f : R →+ R →+ L),
      ∑ j, f (r * b j) (dual j) = ∑ j, f (b j) (dual j * r))
    (inj : Function.Injective (fun v : V => Δ • v)) :
    ∃ s : V →ₗ[R] L, (∀ v, p (s v) = Δ • v) ∧ Function.Injective s ∧
      Disjoint (LinearMap.ker p) (LinearMap.range s) ∧
      ∀ x : L, Δ • x ∈ LinearMap.ker p ⊔ LinearMap.range s := by
  let f (v : V) : R →+ R →+ L :=
    { toFun := fun a =>
        { toFun := fun c => a • t (c • v)
          map_zero' := by simp
          map_add' := by intros; simp [add_smul, smul_add] }
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [add_smul] }
  let s : V →ₗ[R] L :=
    { toFun := fun v => ∑ j, b j • t (dual j • v)
      map_add' := by intros; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r v
        simpa [f, mul_smul, Finset.smul_sum] using (central r (f v)).symm }
  have proj (v : V) : p (s v) = Δ • v := by
    change p (∑ j, b j • t (dual j • v)) = _
    rw [map_sum]
    simp only [map_smul, ht, ← mul_smul, ← Finset.sum_smul, prod, Nat.cast_smul_eq_nsmul]
  have mono : Function.Injective s := by
    intro x y h
    apply inj
    exact (proj x).symm.trans ((congrArg p h).trans (proj y))
  refine ⟨s, proj, mono, Submodule.disjoint_def.mpr ?_, ?_⟩
  · rintro x hx ⟨v, rfl⟩
    have hv : v = 0 := inj (by
      change Δ • v = Δ • (0 : V)
      rw [← proj, smul_zero]
      exact LinearMap.mem_ker.mp hx)
    rw [hv, map_zero]
  · intro x
    refine Submodule.mem_sup.mpr ⟨Δ • x - s (p x), LinearMap.mem_ker.mpr ?_,
      s (p x), ⟨p x, rfl⟩, sub_add_cancel _ _⟩
    rw [map_sub, map_nsmul, proj, sub_self]

end Q473Plus.CE74.D04
