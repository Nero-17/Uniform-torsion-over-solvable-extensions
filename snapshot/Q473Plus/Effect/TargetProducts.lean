import Q473Plus.Effect.TwistScan
namespace Q473Plus.Effect
open Filter
open scoped Pointwise
variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Finite J]
    {l b a : ℕ}

theorem target_products (ha : 0 < a) (V : Submodule K S) (H : Fin l → S)
    (mem : ∀ i, H i ∈ V) (hn : ∀ i, H i ≠ 0) (s : S) (T : J → S)
    (reg : ∀ i j q, s * (H i * T j ^ a) / H q ^ (b*a) ∈
      Algebra.adjoin K ((fun z => z / H q) '' (V : Set S))) :
    ∀ᶠ c : ℕ in atTop, ∀ i j q,
      s * (H i * (T j * H q ^ c)^a) ∈ (V^(b+c))^a := by
  have h : ∀ᶠ k : ℕ in atTop, ∀ i j q,
      s * (H i * T j ^ a) * H q ^ k ∈ V^(b*a+k) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun q =>
      homogeneous_clearing V (mem q) (hn q) _ _ (reg i j q)
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop k] with c hc
  intro i j q
  rw [mul_pow,← pow_mul,← mul_assoc (H i),← mul_assoc,← pow_mul,Nat.add_mul]
  exact hk _ (hc.trans (Nat.le_mul_of_pos_right _ ha)) i j q

theorem target_words (H : Fin l → S) (V : Submodule K S)
    (basis : V = Submodule.span K (Set.range H)) (d : ℕ) :
    (V^d)^a = Submodule.span K (Set.range fun w : Fin a → Fin d → Fin l =>
      ∏ i, ∏ j, H (w i j)) := by
  rw [basis,Submodule.span_pow,← word_range,Submodule.span_pow]
  have e : Set.range (fun w : Fin a → Fin d → Fin l => ∏ i, ∏ j, H (w i j)) =
      Set.range (fun w : Fin d → Fin l => ∏ j, H (w j)) ^ a := by
    let u := Fintype.equivFin (Fin d → Fin l)
    let x := fun i => ∏ j, H (u.symm i j)
    have r : Set.range x = Set.range (fun w : Fin d → Fin l => ∏ j, H (w j)) :=
      u.symm.surjective.range_comp (fun w => ∏ j, H (w j))
    rw [← r,← word_range]
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨u ∘ w,by simp [x]⟩
    · rintro ⟨w,rfl⟩
      exact ⟨u.symm ∘ w,rfl⟩
  rw [e]
end Q473Plus.Effect
