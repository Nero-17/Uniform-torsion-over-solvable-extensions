import Q473VolumePushHilbertHalf
import TowerSubsequence
open Filter Topology AlgebraicGeometry Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 4000000

theorem volume_push_realized_half {ι I : Type} [Fintype ι]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (r q : ℕ) (hq : 0 < q)
    (Y : ℕ → ∀ j, Resolution I j)
    [∀ n k, FiniteDimensional ℂ (Y n (q * k)).regular]
    (Z : ℕ → Scheme.{0}) [∀ n, AlgebraicGeometry.IsIntegral (Z n)]
    [∀ n, Algebra ℂ (Z n).functionField]
    {J : ℕ → Type} [∀ n, Finite (J n)]
    (W : ∀ n, J n → (Z n).Opens) [∀ n j, Nonempty (W n j)]
    [∀ n j, Algebra ℂ Γ(Z n, W n j)]
    (hZ : ∀ n j (z : ℂ), (Z n).germToFunctionField (W n j)
      (algebraMap ℂ Γ(Z n, W n j) z) = algebraMap ℂ (Z n).functionField z)
    (w : ∀ n, ℕ → J n → (Z n).functionFieldˣ) (x : ∀ n, ι → ∀ j, Γ(Z n, W n j))
    {A : ℕ → ℕ → Type} [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    (chart : ∀ n k j, A n k →ₗ[ℂ] Γ(Z n, W n j))
    (generic : ∀ n k, A n k →ₗ[ℂ] (Z n).functionField)
    (matching : ∀ n k t j, genericSection (Z n) (W n) (w n k) j (hZ n j)
      (chart n k j t) = generic n k t)
    (hg : ∀ n k, Function.Injective (generic n k))
    (extension : ∀ n k, ↥(markedCoefficientSpace (Z n) (W n) (hZ n) (w n k) (q * k) (x n))
      →ₗ[ℂ] (Y n (q * k)).regular)
    (he : ∀ n k, Function.Injective (extension n k))
    (hx : ∀ n v i, x n v i ≠ 0)
    [∀ n v i, IsNoetherianRing (Fibre (x n v) i)]
    (B : ∀ n k v, BoundaryAtlas (chart n k) (x n v) (q * k))
    [∀ n k v, FiniteDimensional ℂ (B n k v).sections]
    (rank : ℕ → ι → ℕ) (boundary : ι → Polynomial ℝ) (intersection : ι → ℝ)
    (bd : ∀ i, (boundary i).natDegree ≤ r)
    (lead : ∀ i, (r.factorial : ℝ) * (boundary i).coeff r = intersection i)
    (error : ℕ → ι → Polynomial ℝ)
    (small : ∀ j i, (error j i).degree < (r : WithBot ℕ))
    (mass : ∀ i, Tendsto (fun j => (rank j i : ℝ) / Fintype.card (D j)) atTop (𝓝 0))
    (hilbert : ∀ n i, ∀ᶠ k in atTop, (finrank ℂ (B n k i).sections : ℝ) =
      (rank n i : ℝ) * (boundary i).eval ((q * k : ℕ) : ℝ) + (error n i).eval ((q * k : ℕ) : ℝ))
    (C : ℕ → ℝ) (base : ℕ → ℕ)
    (err : ∀ n, ∀ᶠ k in atTop,
      |(finrank ℂ (A n k) : ℝ) - (Fintype.card (D n) : ℝ) * base (q * k)| ≤
      (Fintype.card (D n) : ℝ) * (C n * ((q * k : ℕ) : ℝ)^r))
    {c : ℝ} (hc : 0 < c)
    (baseBound : ∃ M : ℝ, ∀ᶠ k in atTop, (base (q * k) : ℝ) /
      ((q * k : ℕ) : ℝ)^(r+1) ≤ M)
    (baseValue : c = sInf {t : ℝ | ∀ᶠ k in atTop, (base (q * k) : ℝ) /
      ((q * k : ℕ) : ℝ)^(r+1) ≤ t})
    (T : ℕ → ℕ → Type) [∀ n k, AddCommGroup (T n k)] [∀ n k, Module ℂ (T n k)]
    [∀ n k, FiniteDimensional ℂ (T n k)]
    (embed : ∀ n, ∀ᶠ k in atTop, ∃ f : ↥(Y n (q * k)).regular →ₗ[ℂ] T n k,
      Function.Injective f)
    (p : ℕ → Polynomial ℝ) (degree : ∀ n, (p n).natDegree ≤ r + 1)
    (value : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (T n k) : ℝ) =
      (p n).eval ((q * k : ℕ) : ℝ)) :
    0 < ((r+1).factorial : ℝ) * c / 2 ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal (((r+1).factorial : ℝ) * c / 2) ≤
      limsup (fun j : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
          (Fintype.card (D n) : ℝ))) atTop := by
  let a := fun k : ℕ => (base (q * k) : ℝ) / ((q * k : ℕ) : ℝ)^(r+1)
  let bounds := {t : ℝ | ∀ᶠ k in atTop, a k ≤ t}
  have low : BddBelow bounds := by
    refine ⟨0, ?_⟩
    intro t ht
    obtain ⟨k, hk⟩ := (show ∀ᶠ k in atTop, a k ≤ t from ht).exists
    exact le_trans (by dsimp [a]; positivity : 0 ≤ a k) hk
  have up : ∀ t : ℝ, c < t → ∀ᶠ k in atTop, a k ≤ t := by
    intro t ht
    have h : sInf bounds < t := baseValue ▸ ht
    obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt (show bounds.Nonempty from baseBound) h
    exact (show ∀ᶠ k in atTop, a k ≤ u from hu).mono fun _ hk => hk.trans hut.le
  have near : ∀ t : ℝ, t < c → ∀ N : ℕ, ∃ k ≥ N, t < a k := by
    intro t ht N
    by_contra! bad
    have mem : t ∈ bounds := eventually_atTop.2 ⟨N, bad⟩
    exact ht.not_ge (baseValue.trans_le (csInf_le low mem))
  obtain ⟨φ, hφ, peak⟩ := volume_realizing_subsequence a c up near
  exact volume_push_hilbert_half (D := D) r q hq hφ Y Z W hZ w x chart generic matching
    hg extension he hx B rank boundary intersection bd lead error small mass hilbert
    C base err hc peak T embed p degree value

#print axioms volume_push_realized_half
end Q473Plus.Cad
