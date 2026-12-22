import Q473Plus.Effect.CoverCode
namespace Q473Plus.Effect
open Filter
open scoped Pointwise
variable {k S J : Type} [Field k] [Field S] [Algebra k S] [Fintype J]
    (A : J → Subalgebra k S) (h t : J → Sˣ)

theorem twist_units
    (f : J → Sˣ) (d : J → ℕ)
    (ratios : ∀ j q, (f j : S) * (h q : S)^(d j) ∈ A q)
    (unit : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
    (overlap : ∀ j q, (t j : S) / (t q : S) ∈
      Algebra.adjoin k (insert (((f j : S) * (h q : S)^(d j))⁻¹) (A q : Set S))) :
    ∀ j, ∃ b : ℕ, ∃ v ∈ tupleSpace A h t (b,-1), IsUnit (v.2 j) := by
  intro j
  obtain ⟨b,hb⟩ := refined_clearing A h t f d ratios overlap j
  let s : S := (t j : S) * (f j : S)^b
  have mem : s ∈ chartSpace A h t (((d j*b : ℕ) : ℤ),-1) := by
    intro q
    simpa only [s,chartFactor,div_eq_mul_inv,Units.val_mul,zpow_natCast,Units.val_pow_eq_pow_val,zpow_neg_one,Units.val_inv_eq_inv_val] using hb q
  let v := tupleMap A h t (((d j*b : ℕ) : ℤ),-1) ⟨s,mem⟩
  refine ⟨d j*b,v,⟨⟨s,mem⟩,rfl⟩,?_⟩
  let u : A j := ⟨_,ratios j j⟩
  have e : chartTuple A h t (((d j*b : ℕ) : ℤ),-1) ⟨s,mem⟩ j = u^b := by
    apply Subtype.ext
    change s * chartFactor h t (((d j*b : ℕ) : ℤ),-1) j = ((u : S)^b)
    simp only [s,chartFactor,Units.val_mul,zpow_natCast,Units.val_pow_eq_pow_val,zpow_neg_one,
      Units.val_inv_eq_inv_val,u,mul_pow,pow_mul]
    field_simp
  change IsUnit (chartTuple A h t (((d j*b : ℕ) : ℤ),-1) ⟨s,mem⟩ j)
  rw [e]
  exact (unit j).pow b

theorem all_twist_units {l : ℕ} (H : Fin l → S × (∀ j, A j))
    (mem : ∀ q, H q ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (units : ∀ j, ∃ b : ℕ, ∃ v ∈ tupleSpace A h t (b,-1), IsUnit (v.2 j)) :
    ∀ᶠ b : ℕ in atTop, ∀ j, ∃ v ∈ tupleSpace A h t (b,-1), IsUnit (v.2 j) := by
  apply eventually_all.mpr
  intro j
  obtain ⟨q,hq⟩ := pivot j
  obtain ⟨s,hs⟩ := mem q
  rw [← hs] at hq
  change s.val = _ at hq
  have one : (H q).2 j = 1 := by
    rw [← hs]
    apply Subtype.ext
    change s.val * chartFactor h t (1,0) j = 1
    simp [chartFactor,hq]
  obtain ⟨b,v,hv,uv⟩ := units j
  filter_upwards [eventually_ge_atTop b] with a ha
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ha
  clear ha
  induction r with
  | zero => exact ⟨v,hv,uv⟩
  | succ r ih =>
    obtain ⟨w,hw,uw⟩ := ih
    refine ⟨w * H q,?_,?_⟩
    · have e := tuple_mul A h t _ _ (Submodule.mul_mem_mul hw (mem q))
      simpa [Prod.mk_add_mk,← Nat.add_assoc] using e
    · change IsUnit (w.2 j * (H q).2 j)
      rwa [one,mul_one]
end Q473Plus.Effect
