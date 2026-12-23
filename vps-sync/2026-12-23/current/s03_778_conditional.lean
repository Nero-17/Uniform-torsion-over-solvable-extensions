import Mathlib

namespace Q473Plus.Surface778

variable {R k V W : Type*} [CommRing R] [Field k]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module k W]

def trans (B : V →ₗ[R] V →ₗ[R] R) (v : V) (a : R) (x : V) :=
  x + (a * B x v) • v

theorem preserves (B : V →ₗ[R] V →ₗ[R] R)
    (alt : ∀ x, B x x = 0) (v : V) (a : R) (x y : V) :
    B (trans B v a x) (trans B v a y) = B x y := by
  have h := alt (v + y)
  simp only [map_add, LinearMap.add_apply, alt, zero_add, add_zero] at h
  have skew : B v y = -B y v := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  simp only [trans, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, alt, skew]
  ring

theorem liftTrans (B : V →ₗ[R] V →ₗ[R] R) (C : W →ₗ[k] W →ₗ[k] k)
    (alt : ∀ x, B x x = 0) (r : R →+* k) (p : V →+ W)
    (hr : Function.Surjective r) (hp : Function.Surjective p)
    (hs : ∀ a x, p (a • x) = r a • p x)
    (hb : ∀ x y, r (B x y) = C (p x) (p y)) (w : W) (b : k) :
    ∃ v a, (∀ x y, B (trans B v a x) (trans B v a y) = B x y) ∧
      ∀ x, p (trans B v a x) = trans C w b (p x) := by
  obtain ⟨v, rfl⟩ := hp w
  obtain ⟨a, rfl⟩ := hr b
  refine ⟨v, a, preserves B alt v a, ?_⟩
  intro x
  simp only [trans, map_add, hs, map_mul, hb]

variable {G H : Type*} [Group G] [Group H]

theorem derived (f : G →* H) (D : Subgroup G)
    (hc : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ D)
    (T : W → k → H)
    (gen : Subgroup.closure {g | ∃ w b, T w b = g} = ⊤)
    (lift : ∀ w b, ∃ g, f g = T w b) :
    Subgroup.closure {g : H | ∃ x y : H, x * y * x⁻¹ * y⁻¹ = g} ≤ D.map f := by
  have total : (⊤ : Subgroup H) ≤ f.range := by
    rw [← gen]
    rw [Subgroup.closure_le]
    rintro _ ⟨w, b, rfl⟩
    exact lift w b
  have surj : Function.Surjective f := fun z => total (Subgroup.mem_top z)
  rw [Subgroup.closure_le]
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨u, rfl⟩ := surj x
  obtain ⟨v, rfl⟩ := surj y
  exact ⟨_, hc u v, by simp only [map_mul, map_inv]⟩

theorem conclusion (B : V →ₗ[R] V →ₗ[R] R) (C : W →ₗ[k] W →ₗ[k] k)
    (alt : ∀ x, B x x = 0) (r : R →+* k) (p : V →+ W)
    (hr : Function.Surjective r) (hp : Function.Surjective p)
    (hs : ∀ a x, p (a • x) = r a • p x)
    (hb : ∀ x y, r (B x y) = C (p x) (p y))
    (f : G →* H) (D : Subgroup G)
    (hc : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ D)
    (A : G → V → V) (F : H → W → W) (faithful : Function.Injective F)
    (compat : ∀ g x, F (f g) (p x) = p (A g x))
    (realize : ∀ v a, (∀ x y, B (trans B v a x) (trans B v a y) = B x y) →
      ∃ g, A g = trans B v a)
    (T : W → k → H) (act : ∀ w b, F (T w b) = trans C w b)
    (gen : Subgroup.closure {g | ∃ w b, T w b = g} = ⊤) :
    Subgroup.closure {g : H | ∃ x y : H, x * y * x⁻¹ * y⁻¹ = g} ≤ D.map f := by
  apply derived f D hc T gen
  intro w b
  obtain ⟨v, a, keep, red⟩ := liftTrans B C alt r p hr hp hs hb w b
  obtain ⟨g, hg⟩ := realize v a keep
  refine ⟨g, faithful ?_⟩
  funext y
  obtain ⟨x, rfl⟩ := hp y
  rw [compat, hg, act, red]

end Q473Plus.Surface778
