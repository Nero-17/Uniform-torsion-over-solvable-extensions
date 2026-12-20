import TowerPeriodSource

open Set Filter Topology Q473Plus.Volume
namespace Q473Plus.Cad
variable {U V G : Type} [Group U] [Group V] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
variable {A L : Type} [NormedRing A] [Algebra ℚ A] [LieRing L] [LieAlgebra ℚ L]

theorem period_descent_of_finite_monodromy {B k W : Type} [Group B] [TopologicalSpace B] [T1Space B]
    [NontriviallyNormedField k] [NormedAddCommGroup W] [NormedSpace k W]
    (T : ℕ → Subgroup G) (b : ℕ)
    (ρ : G →* Aˣ) (f : L →ₗ[ℚ] A) (D : LieIdeal ℚ L)
    (S : ℕ → Subgroup (T b)) [∀ j, Fintype (T b ⧸ S j)]
    (sop : ∀ j, IsOpen (S j : Set (T b)))
    [normal : ((retainedKernel ρ f D).comap (T b).subtype).Normal]
    (inside : ∀ j, (retainedKernel ρ f D).comap (T b).subtype ≤ S j)
    (π : U →* V) (sur : Function.Surjective π)
    (γ : U →* T b) (dense : DenseRange γ)
    (μ : U →* B) (M : Subgroup B) (hm : IsPreconnected (M : Set B))
    (hf : (π.ker.map μ : Set B).Finite)
    (hc : ∀ a ∈ π.ker.map μ, ContinuousOn (fun g : B => g * a * g⁻¹) (M : Set B))
    (hn : ∀ a ∈ π.ker.map μ, ∀ g ∈ M, g * a * g⁻¹ ∈ π.ker.map μ)
    (act : B → W →L[k] W) (mul : ∀ a b x, act (a * b) x = act a (act b x))
    (one : ∀ x, act 1 x = x)
    (bracket : W →ₗ[k] W →ₗ[k] W)
    (hl : ∀ a ∈ π.ker.map μ, ∀ x y, act a (bracket x y) = bracket (act a x) (act a y))
    (centre : ∀ x : W, (∀ y : W, bracket x y = 0) → x = 0)
    (curves : ∀ x : W, ∃ c : k → B, (∀ᶠ t in 𝓝 0, c t ∈ M) ∧
      ∀ y : W, HasDerivAt (fun t => act (c t) y) (bracket x y) (0 : k))
    (embed : retainedSum D → W) (inj : Function.Injective embed)
    (α : U → retainedSum D → retainedSum D)
    (betti : ∀ a x, embed (α a x) = act (μ a) (embed x))
    (padic : ∀ a x, f (α a x).val = adjointMatrix ρ (γ a).val (f x.val)) :
    ∃ σ : ∀ j, V →* Equiv.Perm (T b ⧸ S j),
      (∀ j a x, σ j (π a) x = γ a • x) ∧
      (∀ j x y, ∃ v, σ j v x = y) ∧
      ∀ j a n, fixedSheets (σ j (π a)) n =
        fixedSheets (MulAction.toPermHom (T b) (T b ⧸ S j) (γ a)) n := by
  have hs (a : B) (_ : a ∈ π.ker.map μ) : Function.Surjective (act a) := by
    intro x
    exact ⟨act a⁻¹ x,by rw [← mul,mul_inv_cancel,one]⟩
  have h := fibre_trivial M (π.ker.map μ) hm hf hc hn act mul hs bracket hl centre curves
  refine period_descent_of_fibre_image π sur γ dense S sop
    ((retainedKernel ρ f D).comap (T b).subtype) ?_ inside
  intro a ha
  change (γ a).val ∈ retainedKernel ρ f D
  intro x hx
  let y : retainedSum D := ⟨x,hx⟩
  have fix : α a y = y := inj ((betti a y).trans (h (μ a) ⟨a,ha,rfl⟩ _))
  have had : adjointMatrix ρ (γ a).val (f x) = f x :=
    (padic a y).symm.trans (congrArg (fun z : retainedSum D => f z.val) fix)
  unfold adjointMatrix at had
  rw [map_inv] at had
  have he := congrArg (fun z : A => z * (ρ (γ a).val : A)) had
  simpa only [mul_assoc,Units.inv_mul,mul_one] using he

end Q473Plus.Cad
