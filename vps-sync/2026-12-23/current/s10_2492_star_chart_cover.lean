import Mathlib

namespace Q473.StarChart2492

variable {ι : Type*} {v x y z : ι → ℚ} {i j : ι} {t u : ℚ}

def Rep (v x : ι → ℚ) (i : ι) (t : ℚ) (y : ι → ℚ) : Prop :=
  0 ≤ t ∧ (∀ k, 0 ≤ y k) ∧ y i = 0 ∧ ∀ k, x k = t * v k + y k

def Chart (v : ι → ℚ) (i : ι) : Set (ι → ℚ) :=
  {x | ∃ t y, Rep v x i t y}

theorem coeff (hi : 0 < v i) (h : Rep v x i t y) : t = x i / v i := by
  apply (eq_div_iff hi.ne').2
  simpa only [h.2.2.1, add_zero] using (h.2.2.2 i).symm

theorem unique (hi : 0 < v i) (h : Rep v x i t y) (g : Rep v x i u z) :
    t = u ∧ y = z := by
  have e := (coeff hi h).trans (coeff hi g).symm
  subst u
  exact ⟨rfl, funext fun k => add_left_cancel ((h.2.2.2 k).symm.trans (g.2.2.2 k))⟩

theorem chart_iff (hv : ∀ k, 0 ≤ v k) (hi : 0 < v i) :
    x ∈ Chart v i ↔ (∀ k, 0 ≤ x k) ∧ ∀ k, 0 < v k → x i / v i ≤ x k / v k := by
  constructor
  · rintro ⟨t, y, h⟩
    constructor
    · intro k
      rw [h.2.2.2 k]
      exact add_nonneg (mul_nonneg h.1 (hv k)) (h.2.1 k)
    · intro k hk
      rw [← coeff hi h, le_div_iff₀ hk, h.2.2.2 k]
      exact le_add_of_nonneg_right (h.2.1 k)
  · rintro ⟨hx, hm⟩
    refine ⟨x i / v i, fun k => x k - x i / v i * v k,
      div_nonneg (hx i) hi.le, ?_, ?_, ?_⟩
    · intro k
      apply sub_nonneg.mpr
      rcases (hv k).eq_or_lt with e | hk
      · rw [← e, mul_zero]
        exact hx k
      · exact (le_div_iff₀ hk).mp (hm k hk)
    · simp [div_mul_cancel₀ _ hi.ne']
    · intro k
      ring

theorem cover [Fintype ι] (hv : ∀ k, 0 ≤ v k) (hne : v ≠ 0) (hx : ∀ k, 0 ≤ x k) :
    ∃ i, 0 < v i ∧ x ∈ Chart v i := by
  classical
  let s := Finset.univ.filter fun k => 0 < v k
  have hs : s.Nonempty := by
    by_contra hem
    apply hne
    funext k
    exact le_antisymm (le_of_not_gt fun hp => hem ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hp⟩⟩) (hv k)
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image s (fun k => x k / v k) hs
  have hp := (Finset.mem_filter.mp hi).2
  exact ⟨i, hp, (chart_iff hv hp).2 ⟨hx, fun k hk =>
    hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)⟩⟩

def supportForm (v : ι → ℚ) (i j : ι) : (ι → ℚ) →ₗ[ℚ] ℚ where
  toFun x := x j * v i - x i * v j
  map_add' a b := by simp only [Pi.add_apply]; ring
  map_smul' a b := by simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

theorem form_eval (h : Rep v x i t y) (j : ι) :
    supportForm v i j x = y j * v i := by
  change x j * v i - x i * v j = _
  rw [h.2.2.2 j, h.2.2.2 i, h.2.2.1]
  ring

theorem signs (hi : 0 < v i) (hj : 0 < v j) :
    (∀ a ∈ Chart v i, 0 ≤ supportForm v i j a) ∧
    (∀ a ∈ Chart v j, supportForm v i j a ≤ 0) := by
  constructor
  · rintro a ⟨r, b, h⟩
    rw [form_eval h j]
    exact mul_nonneg (h.2.1 j) hi.le
  · rintro a ⟨r, b, h⟩
    have hn : 0 ≤ supportForm v j i a := by
      rw [form_eval h i]
      exact mul_nonneg (h.2.1 i) hj.le
    exact sub_nonpos.mpr (sub_nonneg.mp hn)

theorem intersection (hi : 0 < v i) (hj : 0 < v j) :
    x ∈ Chart v i ∩ Chart v j ↔ ∃ t y, Rep v x i t y ∧ y j = 0 := by
  constructor
  · rintro ⟨⟨r, b, h⟩, g⟩
    have hz := le_antisymm ((signs hi hj).2 x g) ((signs hi hj).1 x ⟨r, b, h⟩)
    rw [form_eval h j] at hz
    exact ⟨r, b, h, (mul_eq_zero.mp hz).resolve_right hi.ne'⟩
  · rintro ⟨r, b, h, hb⟩
    exact ⟨⟨r, b, h⟩, ⟨r, b, h.1, h.2.1, hb, h.2.2.2⟩⟩

theorem face (hi : 0 < v i) (hj : 0 < v j) :
    x ∈ Chart v i ∩ Chart v j ↔ x ∈ Chart v i ∧ supportForm v i j x = 0 := by
  rw [intersection hi hj]
  constructor
  · rintro ⟨r, b, h, hb⟩
    exact ⟨⟨r, b, h⟩, by rw [form_eval h j, hb, zero_mul]⟩
  · rintro ⟨⟨r, b, h⟩, hz⟩
    rw [form_eval h j] at hz
    exact ⟨r, b, h, (mul_eq_zero.mp hz).resolve_right hi.ne'⟩

end Q473.StarChart2492
