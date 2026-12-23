import s08_2106_quad_change

namespace Q473.CE74.QuadChange2106

set_option maxHeartbeats 800000 in
theorem padic_change {σ ι α β γ : Type*} (p : ℕ) [hp : Fact p.Prime]
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    (x y : σ → ℤ_[p]) (w : ι → K) (c t : ℕ) (s : ℤ) (hs : 1 ≤ s)
    (hw : ∀ i, ‖w i‖ ≤ (p : ℝ)^s)
    (approx : ∀ i, (p : ℤ_[p])^(20*c*(t+1)) ∣ y i - x i)
    (L : α → List (Term σ ι)) (Rhs : β → List (Term σ ι)) (H : γ → List (Term σ ι)) :
    let φ := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
    let N : ℕ := 20*c*(t+1)
    (∀ i, ‖value φ x w (L i) - value φ y w (L i)‖ ≤ (p : ℝ)^(2*s-(N : ℤ))) ∧
    (∀ i, ‖value φ x w (Rhs i) - value φ y w (Rhs i)‖ ≤ (p : ℝ)^(2*s-(N : ℤ))) ∧
    (∀ i, ‖value φ x w (H i) - value φ y w (H i)‖ ≤ (p : ℝ)^(2*s-(N : ℤ))) := by
  let φ := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
  let N : ℕ := 20*c*(t+1)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp1
  let F : ℤ → AddSubgroup K := fun i =>
    { carrier := {z | ‖z‖ ≤ (p : ℝ)^(-i)}
      zero_mem' := by
        change ‖(0 : K)‖ ≤ (p : ℝ)^(-i)
        rw [norm_zero]
        exact (zpow_pos hp0 _).le
      add_mem' := fun {a b} ha hb =>
        (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
      neg_mem' := by
        intro a ha
        change ‖-a‖ ≤ (p : ℝ)^(-i)
        rw [norm_neg]
        exact ha }
  have down : Antitone F := by
    intro i j hij z hz
    exact le_trans (show ‖z‖ ≤ (p : ℝ)^(-j) from hz)
      (zpow_le_zpow_right₀ hp1 (neg_le_neg hij))
  have one : (1 : K) ∈ F 0 := by
    change ‖(1 : K)‖ ≤ (p : ℝ)^(-(0 : ℤ))
    simp
  have mul : ∀ {i j : ℤ} {a b : K}, a ∈ F i → b ∈ F j → a*b ∈ F (i+j) := by
    intro i j a b ha hb
    change ‖a‖ ≤ (p : ℝ)^(-i) at ha
    change ‖b‖ ≤ (p : ℝ)^(-j) at hb
    change ‖a*b‖ ≤ (p : ℝ)^(-(i+j))
    rw [norm_mul, neg_add, zpow_add₀ hp0.ne']
    exact mul_le_mul ha hb (norm_nonneg _) (zpow_pos hp0 _).le
  have hw' : ∀ i, w i ∈ F (-s) := by
    intro i
    change ‖w i‖ ≤ (p : ℝ)^(- -s)
    rw [neg_neg]
    exact hw i
  let I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p])}
  have xy : ∀ i, x i - y i ∈ I^N := by
    intro i
    unfold I
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simpa only [neg_sub] using (dvd_neg.mpr (approx i))
  have image : ∀ a ∈ I^N, φ a ∈ F (N : ℤ) := by
    intro a ha
    unfold I at ha
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
    obtain ⟨b, rfl⟩ := ha
    change ‖algebraMap ℚ_[p] K (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p])^N * b))‖ ≤
      (p : ℝ)^(-(N : ℤ))
    rw [norm_algebraMap', PadicInt.algebraMap_apply, PadicInt.norm_coe, norm_mul,
      PadicInt.norm_p_pow]
    exact mul_le_of_le_one_right (zpow_pos hp0 _).le (PadicInt.norm_le_one b)
  obtain ⟨hl, hr, hh⟩ := QuadChange2106.change I x y φ F w c t s hs down one mul hw'
    xy image L Rhs H
  have finish (z : K) (hz : z ∈ F ((N : ℤ)-2*s)) :
      ‖z‖ ≤ (p : ℝ)^(2*s-(N : ℤ)) := by
    change ‖z‖ ≤ (p : ℝ)^(-((N : ℤ)-2*s)) at hz
    rwa [neg_sub] at hz
  exact ⟨fun i => finish _ (hl i), fun i => finish _ (hr i), fun i => finish _ (hh i)⟩

end Q473.CE74.QuadChange2106
