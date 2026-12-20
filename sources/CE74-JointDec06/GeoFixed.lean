import TowerPeriod25Factor
import TowerPeriod25Fixed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

namespace Q473Plus.Cad

open Filter Topology

noncomputable def geoFixedRatio {X : Type} (g : Equiv.Perm X) : ℝ :=
  (Nat.card {x : X // g x = x} : ℝ) / Nat.card X

theorem geoFixedDescent {U V : Type} [Group U] [Group V]
    (π : U →* V) (onto : Function.Surjective π)
    {X : ℕ → Type} [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
    (ρ : ∀ n, U →* Equiv.Perm (X n))
    (triv : ∀ n, ∀ u ∈ π.ker, ∀ x, ρ n u x = x)
    (p : ∀ n, X (n+1) → X n)
    (compat : ∀ n u x, p n (ρ (n+1) u x) = ρ n u (p n x))
    (decay : ∀ u ∉ π.ker,
      Tendsto (fun n => geoFixedRatio (ρ n u)) atTop (𝓝 0)) :
    ∃ σ : ∀ n, V →* Equiv.Perm (X n),
      (∀ n u, σ n (π u) = ρ n u) ∧
      (∀ n v x, p n (σ (n+1) v x) = σ n v (p n x)) ∧
      ∀ v ≠ 1, Tendsto (fun n => geoFixedRatio (σ n v)) atTop (𝓝 0) := by
  choose σ δ h using fun n =>
    period25_factor_levels π onto (ρ n) (ρ (n+1)) (triv n) (triv (n+1))
  have hs : ∀ n u, σ n (π u) = ρ n u := fun n => (h n).1
  refine ⟨σ, hs, ?_, ?_⟩
  · intro n v x
    obtain ⟨u, rfl⟩ := onto v
    rw [hs, hs]
    exact compat n u x
  · intro v hv
    obtain ⟨u, rfl⟩ := onto v
    simpa only [hs] using decay u (show u ∉ π.ker from hv)

end Q473Plus.Cad
