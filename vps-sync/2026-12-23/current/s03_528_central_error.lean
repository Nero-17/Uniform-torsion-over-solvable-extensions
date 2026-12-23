import Mathlib

namespace Q473.CentralError528
open scoped commutatorElement

variable {G : Type*} [Group G]

private theorem product_form (B E : Subgroup G)
    (h : ∀ e ∈ E, ∀ b ∈ B, e * b = b * e) :
    ∀ x ∈ B ⊔ E, ∃ b ∈ B, ∃ e ∈ E, b * e = x := by
  let P : Subgroup G := {
    carrier := {x | ∃ b ∈ B, ∃ e ∈ E, b * e = x}
    one_mem' := ⟨1, B.one_mem, 1, E.one_mem, one_mul 1⟩
    mul_mem' := by
      rintro _ _ ⟨b,hb,e,he,rfl⟩ ⟨d,hd,f,hf,rfl⟩
      refine ⟨_, B.mul_mem hb hd, _, E.mul_mem he hf, ?_⟩
      rw [mul_assoc b e, ← mul_assoc e d, h e he d hd]
      simp only [mul_assoc]
    inv_mem' := by
      rintro _ ⟨b,hb,e,he,rfl⟩
      refine ⟨_, B.inv_mem hb, _, E.inv_mem he, ?_⟩
      rw [mul_inv_rev, h _ (E.inv_mem he) _ (B.inv_mem hb)] }
  have hp : B ⊔ E ≤ P := sup_le
    (fun b hb => ⟨b,hb,1,E.one_mem,mul_one b⟩)
    (fun e he => ⟨1,B.one_mem,e,he,one_mul e⟩)
  exact fun _ hx => hp hx

private theorem mapped (H : Subgroup G) {K : Type*} [Group K] (q : G →* K) :
    ⁅H.map q, H.map q⁆ ≤ (⁅H,H⁆ : Subgroup G).map q := by
  apply Subgroup.commutator_le.mpr
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  refine ⟨_, Subgroup.commutator_mem_commutator hx hy, ?_⟩
  simp only [commutatorElement_def, map_mul, map_inv]

theorem central_error (B E N : Subgroup G) [N.Normal]
    (mixed : ∀ e ∈ E, ∀ b ∈ B, ⁅e,b⁆ ∈ N)
    (errors : ∀ e ∈ E, ∀ f ∈ E, ⁅e,f⁆ ∈ N) :
    let q := QuotientGroup.mk' N
    ⁅(B ⊔ E).map q, (B ⊔ E).map q⁆ = ⁅B.map q, B.map q⁆ ∧
      ⁅B ⊔ E, B ⊔ E⁆ ≤ ⁅B,B⁆ ⊔ N := by
  intro q
  have commute (x y : G) (h : ⁅x,y⁆ ∈ N) : q x * q y = q y * q x := by
    have hz : q ⁅x,y⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr h
    apply commutatorElement_eq_one_iff_mul_comm.mp
    simpa only [commutatorElement_def, map_mul, map_inv] using hz
  have mix : ∀ e ∈ E.map q, ∀ b ∈ B.map q, e * b = b * e := by
    rintro _ ⟨e,he,rfl⟩ _ ⟨b,hb,rfl⟩
    exact commute e b (mixed e he b hb)
  have err : ∀ e ∈ E.map q, ∀ f ∈ E.map q, e * f = f * e := by
    rintro _ ⟨e,he,rfl⟩ _ ⟨f,hf,rfl⟩
    exact commute e f (errors e he f hf)
  have eq : ⁅(B ⊔ E).map q, (B ⊔ E).map q⁆ = ⁅B.map q, B.map q⁆ := by
    rw [Subgroup.map_sup]
    refine le_antisymm (Subgroup.commutator_le.mpr ?_)
      (Subgroup.commutator_mono le_sup_left le_sup_left)
    intro x hx y hy
    obtain ⟨b,hb,e,he,rfl⟩ := product_form _ _ mix x hx
    obtain ⟨d,hd,f,hf,rfl⟩ := product_form _ _ mix y hy
    have h₁ : ⁅e,d*f⁆ = 1 := by
      apply commutatorElement_eq_one_iff_mul_comm.mpr
      rw [← mul_assoc, mix e he d hd, mul_assoc, err e he f hf, mul_assoc]
    have h₂ : ⁅b,f⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (mix f hf b hb).symm
    rw [commutatorElement_mul_left_eq_conj_mul, h₁, mul_one, mul_inv_cancel, one_mul,
      commutatorElement_mul_right_eq_mul_conj, h₂, mul_one, mul_assoc, mul_inv_cancel, mul_one]
    exact Subgroup.commutator_mem_commutator hb hd
  refine ⟨eq, Subgroup.commutator_le.mpr ?_⟩
  intro x hx y hy
  have hz : ⁅q x,q y⁆ ∈ ⁅(B ⊔ E).map q, (B ⊔ E).map q⁆ :=
    Subgroup.commutator_mem_commutator ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  rw [eq] at hz
  obtain ⟨z,hz',heq⟩ := mapped B q hz
  have hn : z⁻¹ * ⁅x,y⁆ ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (z⁻¹ * ⁅x,y⁆) = 1
    rw [map_mul, map_inv, heq]
    simp only [commutatorElement_def, map_mul, map_inv, inv_mul_cancel]
  have hh := (⁅B,B⁆ ⊔ N : Subgroup G).mul_mem
    (show z ∈ ⁅B,B⁆ ⊔ N from (show (⁅B,B⁆ : Subgroup G) ≤ ⁅B,B⁆ ⊔ N from le_sup_left) hz')
    (show z⁻¹ * ⁅x,y⁆ ∈ ⁅B,B⁆ ⊔ N from (show N ≤ ⁅B,B⁆ ⊔ N from le_sup_right) hn)
  simpa only [mul_inv_cancel_left] using hh

end Q473.CentralError528
