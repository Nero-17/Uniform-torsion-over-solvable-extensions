import Q473Plus.Cad.ReductionTopology

open Filter Topology Set
namespace Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]
  {G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])} {D : Subgroup G}
  {k P : Type} [Field k] [Field P] [Algebra k P]

/-- Finite-level generators in the common function field, with all their
geometric translates included. -/
def finiteLevelRing (σ : D →* (P ≃ₐ[k] P)) (B : Subalgebra k P) : Prop :=
  ∃ T : ℕ → Set P,
    B = Algebra.adjoin k {x | ∃ j, ∃ b ∈ T j, ∃ g : D, σ g b = x} ∧
    ∀ j, ∀ b ∈ T j, ∀ g : D, reduceAt G j g.val = 1 → σ g b = b

theorem finiteLevelRing.stable_open {σ : D →* (P ≃ₐ[k] P)} {B : Subalgebra k P}
    (h : finiteLevelRing σ B) :
    (∀ g : D, ∀ b ∈ B, σ g b ∈ B) ∧
      (∀ b ∈ B, IsOpen {g : D | σ g b = b}) := by
  obtain ⟨T,rfl,fixed⟩ := h
  constructor
  · intro g b hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j,y,hy,s,rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨j,y,hy,g*s,by rw [map_mul]; rfl⟩
    | algebraMap a =>
      rw [(σ g).commutes]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hx hy
  · intro b hb
    have near : ∀ᶠ a in 𝓝 (1 : D), σ a b = b := by
      induction hb using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨j,y,hy,s,rfl⟩ := hx
        have op : IsOpen ((reduceAt G j).ker : Set G) :=
          (reduceAt G j).ker.isOpen_of_isClosed_of_finiteIndex (reduceAt_closed G j 1)
        have nh : ∀ᶠ a in 𝓝 (1 : D), (s⁻¹ * a * s).val ∈ (reduceAt G j).ker :=
          (op.preimage (show Continuous (fun a : D => (s⁻¹ * a * s).val) by
            fun_prop)).mem_nhds (by simp)
        filter_upwards [nh] with a ha
        have hf := fixed j y hy (s⁻¹ * a * s) ha
        change (σ a * σ s) y = σ s y
        rw [← map_mul, show a*s = s*(s⁻¹*a*s) by group, map_mul]
        exact congrArg (σ s) hf
      | algebraMap a => exact Eventually.of_forall fun g => (σ g).commutes a
      | add x y _ _ hx hy =>
        filter_upwards [hx,hy] with a ha hb
        rw [map_add,ha,hb]
      | mul x y _ _ hx hy =>
        filter_upwards [hx,hy] with a ha hb
        rw [map_mul,ha,hb]
    apply isOpen_iff_mem_nhds.mpr
    intro g hg
    have ht : Tendsto (fun a : D => g⁻¹ * a) (𝓝 g) (𝓝 1) := by
      have hc : Continuous (fun a : D => g⁻¹ * a) := continuous_const.mul continuous_id
      simpa using hc.tendsto g
    filter_upwards [ht.eventually near] with a ha
    change σ g b = b at hg
    change σ a b = b
    calc
      σ a b = σ (g * (g⁻¹ * a)) b := by rw [mul_inv_cancel_left]
      _ = σ g (σ (g⁻¹ * a) b) := by rw [map_mul]; rfl
      _ = b := by rw [ha,hg]

end Q473Plus.Cad

