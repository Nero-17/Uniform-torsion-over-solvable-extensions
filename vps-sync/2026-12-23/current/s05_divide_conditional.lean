import Mathlib

namespace Q473.S05Divide

variable {L : Type*} [AddCommGroup L]

section
variable {R : Type*} [CommRing R] [Module R L]

noncomputable def split (p : L →ₗ[R] L) (hp : ∀ x, p (p x) = p x) :
    (LinearMap.range p × LinearMap.ker p) ≃ₗ[R] L where
  toFun z := z.1.val + z.2.val
  invFun x := (⟨p x, x, rfl⟩, ⟨x - p x, by
    change p (x - p x) = 0
    rw [map_sub, hp, sub_self]⟩)
  left_inv := by
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    obtain ⟨x, rfl⟩ := hu
    change p v = 0 at hv
    apply Prod.ext <;> apply Subtype.ext
    · change p (p x + v) = p x
      rw [map_add, hp, hv, add_zero]
    · change p x + v - p (p x + v) = v
      rw [map_add, hp, hv, add_zero, add_comm, add_sub_cancel_right]
  right_inv := by
    intro x
    change p x + (x - p x) = x
    abel
  map_add' := by
    intro x y
    change (x.1.val + y.1.val) + (x.2.val + y.2.val) =
      (x.1.val + x.2.val) + (y.1.val + y.2.val)
    abel
  map_smul' := by
    intro c x
    change c • x.1.val + c • x.2.val = c • (x.1.val + x.2.val)
    exact (smul_add c x.1.val x.2.val).symm

end

-- Keep both basis arguments on the inherited submodule actions used by split.
attribute [local instance high] Submodule.module Prod.instModule

variable [Module ℤ L]

open Matrix

theorem divide {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (p : L →ₗ[ℤ] L) (hp : ∀ x, p (p x) = p x)
    (B : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (hs : ∀ x y, B (p x) y = B x (p y))
    (a : Module.Basis ι ℤ (LinearMap.range p))
    (b : Module.Basis κ ℤ (LinearMap.ker p))
    (T : Matrix ι ι ℤ) (ht : ∀ i j, B (a i).val (a j).val = T i j) :
    let c := (a.prod b).map (split p hp)
    let G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ := Matrix.of fun i j => B (c i) (c j)
    T.det ∣ G.det ∧ (G.det ≠ 0 → |T.det| ≤ |G.det|) := by
  intro c G
  let K : Matrix κ κ ℤ := Matrix.of fun i j => B (b i).val (b j).val
  have ca (i : ι) : c (.inl i) = (a i).val := by
    simp [c, split]
  have cb (i : κ) : c (.inr i) = (b i).val := by
    simp [c, split]
  have ha (i : ι) : p (a i).val = (a i).val := by
    obtain ⟨x, hx⟩ := (a i).property
    rw [← hx, hp]
  have hb (i : κ) : p (b i).val = 0 := (b i).property
  have e : G = fromBlocks T 0 0 K := by
    ext i j
    cases i <;> cases j <;> rename_i i j
    · simp [G, ca, ht]
    · have h := hs (a i).val (b j).val
      rw [ha, hb, map_zero] at h
      simp [G, ca, cb, h]
    · have h := hs (b i).val (a j).val
      rw [hb, ha, map_zero, LinearMap.zero_apply] at h
      simp [G, ca, cb, h.symm]
    · simp [G, cb, K]
  have hd : T.det ∣ G.det := ⟨K.det, by rw [e, det_fromBlocks_zero₂₁]⟩
  refine ⟨hd, fun hn => Int.le_of_dvd (abs_pos.mpr hn) ?_⟩
  exact ⟨|K.det|, by rw [e, det_fromBlocks_zero₂₁, abs_mul]⟩

end Q473.S05Divide
