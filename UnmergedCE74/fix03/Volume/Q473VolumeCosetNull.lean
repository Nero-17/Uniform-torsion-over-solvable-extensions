import Q473VolumeInvariantNull

open Filter Topology MeasureTheory
namespace Q473Plus.Cad

variable {G : Type} [Group G]

def volumeCosetMap {H K : Subgroup G} (h : H ≤ K) : G ⧸ H → G ⧸ K :=
  Quotient.lift (fun g : G => (↑g : G ⧸ K)) (by
    intro a b hab
    have he : (↑a : G ⧸ H) = ↑b := Quotient.sound hab
    exact QuotientGroup.eq.mpr (h (QuotientGroup.eq.mp he)))

open scoped Classical in
theorem volume_coset_null (H : Subgroup G) (T : ℕ → Subgroup G)
    (anti : Antitone T) (inside : ∀ n, H ≤ T n)
    (inter : ∀ g : G, (∀ n, g ∈ T n) → g ∈ H)
    [MeasurableSpace (G ⧸ H)] [∀ n, Fintype (G ⧸ T n)]
    (μ : Measure (G ⧸ H)) [IsProbabilityMeasure μ]
    (inv : ∀ (g : G) (A : Set (G ⧸ H)), MeasurableSet A →
      μ ((fun x : G ⧸ H => g • x) ⁻¹' A) = μ A)
    (meas : ∀ n d, MeasurableSet {x | volumeCosetMap (inside n) x = d})
    (γ : G) (k : ℕ) (null : μ {x : G ⧸ H | (γ ^ k) • x = x} = 0) :
    Tendsto (fun n =>
      ((Finset.univ.filter fun d : G ⧸ T n => (γ ^ k) • d = d).card : ℝ) /
        Fintype.card (G ⧸ T n)) atTop (𝓝 0) := by
  refine (volume_invariant_null_of_power (G := G) (D := fun n => G ⧸ T n)
    μ inv (fun n => volumeCosetMap (inside n)) ?_ meas ?_ ?_ γ k null).congr' ?_
  · intro n g x
    induction x using Quotient.inductionOn with
    | _ a => rfl
  · intro n m h x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        change (↑a : G ⧸ T m) = ↑b → (↑a : G ⧸ T n) = ↑b
        exact fun he => QuotientGroup.eq.mpr (anti h (QuotientGroup.eq.mp he))
  · intro x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        change (∀ n, (↑a : G ⧸ T n) = ↑b) → (↑a : G ⧸ H) = ↑b
        exact fun he => QuotientGroup.eq.mpr (inter _ fun n => QuotientGroup.eq.mp (he n))

  · filter_upwards with n
    apply congrArg (fun z : ℕ => (z : ℝ) / Fintype.card (G ⧸ T n))
    apply congrArg Finset.card
    ext d
    simp only [Finset.mem_filter]
end Q473Plus.Cad

