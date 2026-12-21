import Q473VolumeEnvelopeMarked
import Q473VolumeEnvelopeArithmetic
open Filter Module Topology Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem volume_envelope_lower {J : Type} [Fintype J]
    (r : ℕ) (q : J → Polynomial ℝ) (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (q i).coeff r = intersection i)
    {S : ℕ → J → Type} [∀ n i, Fintype (S n i)]
    (marked : ∀ n i, S n i → Prop) [∀ n i, DecidablePred (marked n i)]
    (d m ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop)
    {A B : ℕ → ℕ → Type} [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    [∀ n k, AddCommGroup (B n k)] [∀ n k, Module ℂ (B n k)]
    (res : ∀ n k, A n k →ₗ[ℂ] B n k)
    (hm : Tendsto m atTop atTop) (bd : ∀ i, (q i).natDegree ≤ r)
    (ray : ℕ → ℕ → J → ℕ)
    (cost : ∀ n k, finrank ℂ (LinearMap.range (res n k)) ≤
      ∑ i, m k * ray n k i)
    (localBound : ∀ n i, ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (ray n k i : ℝ) ≤
        ((Finset.univ.filter (marked n i)).card : ℝ) * (q i).eval (m k : ℝ) + E.eval (m k : ℝ))
    (cL : ℝ) (f : ℕ → ℕ → ℝ)
    {G : ℕ → Type} [∀ k, AddCommGroup (G k)] [∀ k, Module ℂ (G k)]
    {R : ℕ → ℕ → Type} [∀ n k, AddCommGroup (R n k)] [∀ n k, Module ℂ (R n k)]
    (lower : ∀ n, ∀ᶠ k in atTop, ∃ lo : ℕ,
      d n * lo ≤ finrank ℂ (A n k) ∧ finrank ℂ (G k) ≤ lo + finrank ℂ (R n k))
    (small : ∀ n, Tendsto (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (R n k)) atTop (𝓝 0))
    (main : Tendsto (fun k => ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
      finrank ℂ (G (ψ k))) atTop (𝓝 cL))
    (dim : ∀ n k, ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (LinearMap.ker (res n k)) ≤ f n (m k))
    (hne : ∀ n, {x : ℝ | ∀ᶠ j in atTop, f n j ≤ x}.Nonempty) :
    ∀ n, (d n : ℝ) * cL - ((r+1 : ℕ) : ℝ) *
      (∑ i, intersection i * ((Finset.univ.filter (marked n i)).card : ℝ)) ≤
        sInf {x : ℝ | ∀ᶠ j in atTop, f n j ≤ x} := by
  refine volume_envelope_marked r q intersection lead marked d m ψ hψ res hm bd ray
    cost localBound cL f (fun n k => (d n : ℝ) *
      (((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) * finrank ℂ (G (ψ k)) -
       ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) * finrank ℂ (R n (ψ k)))) ?_ ?_ dim hne
  · intro n
    simpa only [Function.comp_apply, sub_zero] using
      (main.sub ((small n).comp hψ)).const_mul (d n : ℝ)
  · intro n
    filter_upwards [hψ.eventually (lower n)] with k hk
    obtain ⟨lo, ha, hb⟩ := hk
    exact volume_lower_envelope_arithmetic (d n) _ lo _ _
      (((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1)) (by positivity) hb ha
#print axioms volume_envelope_lower
end Q473Plus.Cad
