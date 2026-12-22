import Q473Plus.Volume.StageGeometry
import Q473Plus.Cad.Fibre
open Set Filter Topology
namespace Q473Plus.Cad
variable {U V G : Type} [Group U] [Group V] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]

theorem descend_cover (π : U →* V) (sur : Function.Surjective π)
    (γ : U →* G) (dense : DenseRange γ) (H : Subgroup G) (op : IsOpen (H : Set G))
    (triv : ∀ a, π a = 1 → ∀ x : G ⧸ H, γ a • x = x) :
    ∃ σ : V →* Equiv.Perm (G ⧸ H), (∀ a x, σ (π a) x = γ a • x) ∧
      ∀ x y, ∃ v, σ v x = y := by
  choose t ht using sur
  have same (a b : U) (h : π a = π b) (x : G ⧸ H) : γ a • x = γ b • x := by
    have e := triv (b⁻¹ * a) (by rw [map_mul,map_inv,h,inv_mul_cancel]) x
    rw [map_mul,map_inv,mul_smul] at e
    exact inv_smul_eq_iff.mp e
  let σ : V →* Equiv.Perm (G ⧸ H) :=
    { toFun := fun v => MulAction.toPerm (γ (t v))
      map_one' := by
        ext x
        change γ (t 1) • x = x
        rw [same (t 1) 1 (by rw [ht,map_one]),map_one,one_smul]
      map_mul' := by
        intro a b
        ext x
        change γ (t (a*b)) • x = γ (t a) • γ (t b) • x
        rw [same _ (t a*t b) (by rw [ht,map_mul,ht,ht]),map_mul,mul_smul] }
  have ev (a : U) (x : G ⧸ H) : σ (π a) x = γ a • x :=
    same _ _ (ht _) x
  refine ⟨σ,ev,?_⟩
  intro x y
  induction x using QuotientGroup.induction_on with
  | _ x =>
    induction y using QuotientGroup.induction_on with
    | _ y =>
      have ho : IsOpen {g : G | y⁻¹ * (g*x) ∈ H} :=
        op.preimage (continuous_const.mul (continuous_id.mul continuous_const))
      obtain ⟨g,hg,a,rfl⟩ := (mem_closure_iff.mp (dense (y*x⁻¹))) _ ho
        (by change y⁻¹ * (y*x⁻¹*x) ∈ H; simp)
      refine ⟨π a,?_⟩
      rw [ev]
      change ((γ a * x : G) : G ⧸ H) = (y : G ⧸ H)
      exact (QuotientGroup.eq.mpr hg).symm

variable {A L : Type} [NormedRing A] [Algebra ℚ A] [LieRing L] [LieAlgebra ℚ L]

theorem descend_stage (T : ℕ → Subgroup G) (b : ℕ) (op : ∀ j, IsOpen (T j : Set G))
    (ρ : G →* Aˣ) (f : L →ₗ[ℚ] A) (D : LieIdeal ℚ L)
    (stable : ∀ n (g : T b), g.val ∈ retainedKernel ρ f D →
      ∀ q : T b ⧸ (T (b+n)).comap (T b).subtype, g • q = q)
    (π : U →* V) (sur : Function.Surjective π)
    (γ : U →* T b) (dense : DenseRange γ)
    (triv : ∀ a, π a = 1 → ∀ x ∈ retainedSum D,
      adjointMatrix ρ (γ a).val (f x) = f x) :
    ∀ n, ∃ σ : V →* Equiv.Perm (T b ⧸ (T (b+n)).comap (T b).subtype),
      (∀ a x, σ (π a) x = γ a • x) ∧ ∀ x y, ∃ v, σ v x = y := by
  intro n
  apply descend_cover π sur γ dense _ ((op _).preimage continuous_subtype_val)
  intro a ha
  apply stable
  intro x hx
  have h := triv a ha x hx
  unfold adjointMatrix at h
  rw [map_inv] at h
  have he := congrArg (fun z : A => z * (ρ (γ a).val : A)) h
  simpa only [mul_assoc,Units.inv_mul,mul_one] using he

theorem descend_stage_of_fibre {B k W : Type} [Group B] [TopologicalSpace B] [T1Space B]
    [NontriviallyNormedField k] [NormedAddCommGroup W] [NormedSpace k W]
    (T : ℕ → Subgroup G) (b : ℕ) (op : ∀ j, IsOpen (T j : Set G))
    (ρ : G →* Aˣ) (f : L →ₗ[ℚ] A) (D : LieIdeal ℚ L)
    (stable : ∀ n (g : T b), g.val ∈ retainedKernel ρ f D →
      ∀ q : T b ⧸ (T (b+n)).comap (T b).subtype, g • q = q)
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
    ∀ n, ∃ σ : V →* Equiv.Perm (T b ⧸ (T (b+n)).comap (T b).subtype),
      (∀ a x, σ (π a) x = γ a • x) ∧ ∀ x y, ∃ v, σ v x = y := by
  have hs (a : B) (_ : a ∈ π.ker.map μ) : Function.Surjective (act a) := by
    intro x
    exact ⟨act a⁻¹ x,by rw [← mul,mul_inv_cancel,one]⟩
  have h := fibre_trivial M (π.ker.map μ) hm hf hc hn act mul hs bracket hl centre curves
  apply descend_stage T b op ρ f D stable π sur γ dense
  intro a ha x hx
  let y : retainedSum D := ⟨x,hx⟩
  have fix : α a y = y := inj ((betti a y).trans (h (μ a) ⟨a,ha,rfl⟩ _))
  exact (padic a y).symm.trans (congrArg (fun z : retainedSum D => f z.val) fix)
end Q473Plus.Cad
