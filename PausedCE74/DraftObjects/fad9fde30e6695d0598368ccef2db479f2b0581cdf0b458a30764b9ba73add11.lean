import Q473VolumeJointRetainedRegularGrowth
import Q473Plus.Volume.AtlasCost
open Q473Plus.Volume.Cartier
open Filter Module Topology
namespace Q473Plus.Cad

theorem volume_joint_regular_liminf {J : Type} [Fintype J]
    (r : ℕ) (q : J → Polynomial ℝ) (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (q i).coeff r = intersection i)
    {S : ℕ → J → Type} [∀ n i, Fintype (S n i)]
    (marked : ∀ n i, S n i → Prop) [∀ n i, DecidablePred (marked n i)]
    (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ))
    (d φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (mass : ∀ i, Tendsto (fun n =>
      ((Finset.univ.filter (marked n i)).card : ℝ) / d n) atTop (𝓝 0))
    (hd : ∀ n, 0 < d n) (m ψ : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hψ : Tendsto ψ atTop atTop)
    {A B : ℕ → ℕ → Type} [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    [∀ n k, AddCommGroup (B n k)] [∀ n k, Module ℂ (B n k)]
    (res : ∀ n k, A n k →ₗ[ℂ] B n k)
    (upper : ∀ n, ∀ t : ℝ, (∑ i, ((r+1).factorial : ℝ) *
      (Polynomial.C ((Finset.univ.filter (marked n i)).card : ℝ) * q i +
        error n i).coeff r) < t →
      ∀ᶠ k in atTop, ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
        finrank ℂ (LinearMap.range (res n k)) < t)
    {c : ℝ} (hc : 0 < c)
    (peak : ∀ᶠ n in atTop, ∀ᶠ k in atTop, c ≤
      ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
        finrank ℂ (A (φ n) (ψ k)) / d (φ n))
    {I : Type} (Y : ℕ → ∀ j, Resolution I j)
    [∀ n k, FiniteDimensional ℂ (Y n (m k)).regular]
    {F : ℕ → Type} [∀ n, Field (F n)] [∀ n, Algebra ℂ (F n)]
    (generic : ∀ n k, A n k →ₗ[ℂ] F n) (faithful : ∀ n k, Function.Injective (generic n k))
    (pull : ∀ n k, LinearMap.ker (res n k) →ₗ[ℂ] (Y n (m k)).M)
    (regular : ∀ n k a, pull n k a ∈ (Y n (m k)).regular)
    (read : ∀ n k, (Y n (m k)).M → F n) (unit : ∀ n, ℕ → (F n)ˣ)
    (compat : ∀ n k a, read n k (pull n k a) = (unit n k : F n) * generic n k a.val) :
    ENNReal.ofReal (c / 2) ≤ liminf (fun n : ℕ =>
      limsup (fun j : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
          finrank ℂ (Y (φ n) j).regular / d (φ n))) atTop) atTop := by
  let embed : ∀ n k, LinearMap.ker (res n k) →ₗ[ℂ] (Y n (m k)).regular :=
    fun n k => (pull n k).codRestrict (Y n (m k)).regular (regular n k)
  have hinj : ∀ n k, Function.Injective (embed n k) := by
    intro n k a b h
    have he : pull n k a = pull n k b :=
      congrArg (fun z : (Y n (m k)).regular => z.val) h
    have hr := congrArg (read n k) he
    rw [compat, compat] at hr
    exact Subtype.ext (faithful n k (mul_left_cancel₀ (unit n k).ne_zero hr))
  have growth := volume_joint_retained_regular_growth r q intersection lead marked error small
    d φ hφ mass hd m ψ hm hψ res upper hc peak Y embed hinj
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [growth] with n hn
  obtain ⟨_, a, _, hg⟩ := hn
  apply le_sInf
  intro b hb
  change ∀ᶠ j : ℕ in atTop, ENNReal.ofReal
    (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
      finrank ℂ (Y (φ n) j).regular / d (φ n)) ≤ b at hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  obtain ⟨k, _, hk, hp, _⟩ := hg 0 N
  exact (ENNReal.ofReal_le_ofReal hp.le).trans (hN _ hk.le)
end Q473Plus.Cad
