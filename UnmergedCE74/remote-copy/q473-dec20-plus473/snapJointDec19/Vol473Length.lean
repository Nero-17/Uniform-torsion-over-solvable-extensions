import Mathlib

namespace Q473Plus.Hilbert

open Module LinearMap

theorem principal_length (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] (x : A) (e : ℕ) (hz : x ^ e = 0)
    (hn : ∀ i < e, x ^ i ≠ 0) (hm : ∀ y : A, ¬ IsUnit y → x ∣ y) :
    finrank K A = e * finrank K (A ⧸ Ideal.span ({x} : Set A)) := by
  let m : ℕ → A →ₗ[K] A := fun i => LinearMap.mul K A (x ^ i)
  let t : A →ₗ[K] A := LinearMap.mul K A x
  let q := (Ideal.Quotient.mkₐ K (Ideal.span ({x} : Set A))).toLinearMap
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hr : LinearMap.range t = LinearMap.ker q := by
    ext y
    rw [LinearMap.mem_ker]
    change (∃ a : A, x * a = y) ↔ Ideal.Quotient.mk (Ideal.span ({x} : Set A)) y = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  have hd : finrank K (LinearMap.ker t) =
      finrank K (A ⧸ Ideal.span ({x} : Set A)) := by
    have ht := t.finrank_range_add_finrank_ker
    have h := q.finrank_range_add_finrank_ker
    rw [hr] at ht
    rw [LinearMap.range_eq_top.mpr hq, finrank_top] at h
    omega
  have hstep (i : ℕ) (hi : i < e) :
      finrank K (LinearMap.ker (m (i + 1))) =
        finrank K (LinearMap.ker (m i)) + finrank K (LinearMap.ker t) := by
    let f := t.domRestrict (LinearMap.ker (m (i + 1)))
    have hf : LinearMap.range f = LinearMap.ker (m i) := by
      ext y
      rw [LinearMap.mem_ker]
      change (∃ a, f a = y) ↔ x ^ i * y = 0
      constructor
      · rintro ⟨a, rfl⟩
        change x ^ i * (x * (a : A)) = 0
        rw [← mul_assoc, ← pow_succ]
        exact a.property
      · intro hy
        have hnu : ¬ IsUnit y := by
          intro hu
          obtain ⟨b, hb⟩ := hu.exists_right_inv
          apply hn i hi
          calc
            x ^ i = x ^ i * (y * b) := by rw [hb, mul_one]
            _ = 0 := by rw [← mul_assoc, hy, zero_mul]
        obtain ⟨a, rfl⟩ := hm y hnu
        refine ⟨⟨a, ?_⟩, rfl⟩
        change x ^ (i + 1) * a = 0
        rwa [pow_succ, mul_assoc]
    let g : LinearMap.ker f →ₗ[K] LinearMap.ker t :=
      { toFun := fun a => ⟨a.val.val, a.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hg : Function.Bijective g := by
      constructor
      · intro a b h
        have heq : a.val.val = b.val.val :=
          congrArg (fun z : LinearMap.ker t => (z : A)) h
        exact Subtype.ext (Subtype.ext heq)
      · intro a
        have ha : x * (a : A) = 0 := a.property
        have hb : (a : A) ∈ LinearMap.ker (m (i + 1)) := by
          change x ^ (i + 1) * (a : A) = 0
          rw [pow_succ, mul_assoc, ha, mul_zero]
        exact ⟨⟨⟨a.val, hb⟩, ha⟩, rfl⟩
    have h := f.finrank_range_add_finrank_ker
    rw [hf, (LinearEquiv.ofBijective g hg).finrank_eq] at h
    exact h.symm
  have hs (i : ℕ) (hi : i ≤ e) :
      finrank K (LinearMap.ker (m i)) = i * finrank K (LinearMap.ker t) := by
    induction i with
    | zero =>
      have h : LinearMap.ker (m 0) = ⊥ := by
        ext y
        rw [LinearMap.mem_ker, Submodule.mem_bot]
        change x ^ 0 * y = 0 ↔ y = 0
        simp
      simp [h]
    | succ i ih =>
      rw [hstep i hi, ih (Nat.le_of_succ_le hi), Nat.succ_mul]
  have he : LinearMap.ker (m e) = ⊤ := by
    apply top_unique
    intro y _
    change x ^ e * y = 0
    rw [hz, zero_mul]
  have h := hs e le_rfl
  rw [he, finrank_top, hd] at h
  exact h

end Q473Plus.Hilbert
