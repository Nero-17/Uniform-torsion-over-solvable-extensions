import Mathlib

namespace Q473.Dynkin2174
open Filter Topology

/-- The projection identity is used only on a positive homogeneous Lie component. -/
theorem project {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (j : ℕ) (hj : 0 < j) (P : V) (D : V →ₗ[K] V)
    (hom lie : V → Prop) (hh : hom P) (hl : lie P)
    (dynkin : ∀ v, hom v → lie v → D v = (j : K) • v) :
    (j : K)⁻¹ • D P = P := by
  rw [dynkin P hh hl, inv_smul_smul₀ (by exact_mod_cast hj.ne')]

theorem loss (j f l d : ℤ) (hf : -j ≤ f) (hl : -j ≤ l) (hd : -j ≤ d) :
    -3*j ≤ f+l+d := by omega

variable {G : Type} [AddCommGroup G] [UniformSpace G] [IsUniformAddGroup G]
  [NonarchimedeanAddGroup G] [CompleteSpace G]

/-- Degree n+3. The word count records occurrences of X, and the depth
shift by a for each such occurrence comes from multilinearity. -/
theorem tail {W : Type} (F : ℤ → AddSubgroup G) (dec : Antitone F)
    (basis : ∀ U ∈ 𝓝 (0 : G), ∃ m : ℕ, (F m : Set G) ⊆ U)
    (closed : ∀ i, IsClosed (F i : Set G))
    (a : ℕ) (words : ℕ → Finset W) (count : W → ℕ)
    (hasX : ∀ n, ∀ w ∈ words n, 1 ≤ count w)
    (term : ℕ → W → G) (v : ℕ → W → ℤ)
    (coeff : ∀ n, ∀ w ∈ words n, -3*((n : ℤ)+3) ≤ v n w)
    (nested : ∀ n, ∀ w ∈ words n, term n w ∈
      F (12*((n : ℤ)+1) + (a : ℤ)*count w + v n w)) :
    let b := fun n => ∑ w ∈ words n, term n w
    Summable b ∧ (∑' n, b n) ∈ F ((a : ℤ)+1) := by
  intro b
  have depth (n : ℕ) : b n ∈ F ((a : ℤ)+1+n) := by
    apply AddSubgroup.sum_mem
    intro w hw
    have ha := Nat.mul_le_mul_left a (hasX n w hw)
    rw [Nat.mul_one] at ha
    have ha' : (a : ℤ) ≤ (a : ℤ)*count w := by exact_mod_cast ha
    have hv := coeff n w hw
    exact dec (show (a : ℤ)+1+n ≤ 12*((n : ℤ)+1) + (a : ℤ)*count w + v n w by
      omega) (nested n w hw)
  have hs : Summable b := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨m, hm⟩ := basis U hU
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hm (dec (show (m : ℤ) ≤ (a : ℤ)+1+n by omega) (depth n))
  refine ⟨hs, (closed _).mem_of_tendsto hs.hasSum ?_⟩
  apply Eventually.of_forall
  intro s
  apply AddSubgroup.sum_mem
  intro n _
  exact dec (show (a : ℤ)+1 ≤ (a : ℤ)+1+n by omega) (depth n)

end Q473.Dynkin2174
