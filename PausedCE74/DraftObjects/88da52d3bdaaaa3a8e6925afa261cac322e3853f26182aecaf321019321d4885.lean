import Q473VolumeCosetNull
import Q473VolumeFibreDegree

open Filter Topology MeasureTheory
namespace Q473Plus.Cad

open scoped Classical in
theorem volume_coset_fibre_normalization {G : Type} [Group G]
    (T : ℕ → Subgroup G) (anti : Antitone T) (b : ℕ)
    (H : Subgroup (T b))
    (inside : ∀ n, H ≤ (T n).comap (T b).subtype)
    (inter : ∀ g : T b, (∀ n, g ∈ (T n).comap (T b).subtype) → g ∈ H)
    [MeasurableSpace (T b ⧸ H)]
    [∀ n, Fintype (T b ⧸ (T n).comap (T b).subtype)]
    (μ : Measure (T b ⧸ H)) [IsProbabilityMeasure μ]
    (inv : ∀ (g : T b) (A : Set (T b ⧸ H)), MeasurableSet A →
      μ ((fun x : T b ⧸ H => g • x) ⁻¹' A) = μ A)
    (meas : ∀ n d, MeasurableSet {x | volumeCosetMap (inside n) x = d})
    (γ : T b) (k : ℕ) (null : μ {x : T b ⧸ H | (γ ^ k) • x = x} = 0) :
    (∀ n (hn : b ≤ n), (T n).index =
      Nat.card {x : G ⧸ T n // volumeCosetMap (anti hn) x = ↑(1 : G)} * (T b).index) ∧
    Tendsto (fun n =>
      ((Finset.univ.filter fun d : T b ⧸ (T n).comap (T b).subtype =>
        (γ ^ k) • d = d).card : ℝ) /
      (Nat.card {x : G ⧸ T (max b n) //
        volumeCosetMap (anti (le_max_left b n)) x = ↑(1 : G)} : ℝ)) atTop (𝓝 0) := by
  have degree (n : ℕ) (hn : b ≤ n) :
      Nat.card {x : G ⧸ T n // volumeCosetMap (anti hn) x = ↑(1 : G)} =
      Fintype.card (T b ⧸ (T n).comap (T b).subtype) := by
    rw [← Nat.card_congr (reductionBaseFibreEquiv (T n) (T b)
      (volumeCosetMap (anti hn)) (fun _ => rfl)), Nat.card_eq_fintype_card]
  constructor
  · intro n hn
    rw [degree n hn]
    exact stage_degree_card T anti b n hn
  · have h := volume_coset_null H (fun n => (T n).comap (T b).subtype)
      (fun _ _ h _ hx => anti h hx) inside inter μ inv meas γ k null
    apply h.congr'
    filter_upwards [eventually_ge_atTop b] with n hn
    have cardEq := (degree (max b n) (le_max_left b n)).trans
      (congrArg (fun j => Fintype.card (T b ⧸ (T j).comap (T b).subtype))
        (max_eq_right hn))
    exact congrArg (fun d : ℕ =>
      ((Finset.univ.filter fun z : T b ⧸ (T n).comap (T b).subtype =>
        (γ ^ k) • z = z).card : ℝ) / (d : ℝ)) cardEq.symm

end Q473Plus.Cad

