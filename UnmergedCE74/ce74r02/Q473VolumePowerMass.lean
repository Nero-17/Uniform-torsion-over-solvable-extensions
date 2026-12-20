import Q473VolumePower
import TowerBranches

open Filter Topology Q473Plus.Volume
open scoped Classical
namespace Q473Plus.Cad

private theorem powerMass_sum_zero {I : Type} (s : Finset I) (f : ℕ → I → ℝ)
    (h : ∀ i ∈ s, Tendsto (fun n => f n i) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ s, f n i) atTop (𝓝 0) := by
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  | @insert i s hi ih =>
    have a := h i (Finset.mem_insert_self i s)
    have b := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi, add_zero] using a.add b

/-- A single vanishing majorant for all short-ray fixed-point tests. -/
theorem volume_short_ray_power_mass {J A : Type} [Fintype J] [Group A]
    (ρ : J → A) (w : J → ℝ) (hw : ∀ i, 0 < w i)
    {D : ℕ → Type} [∀ n, Fintype (D n)] (σ : ∀ n, J → Equiv.Perm (D n))
    (null : ∀ i (k : ℕ), ρ i ^ k ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0)) :
    ∃ powers : J → Finset ℕ,
      (∀ i k, k ∈ powers i → 0 < k ∧ ρ i ^ k ≠ 1) ∧
      (∀ i (e : ℕ), 0 < e →
        (if orderOf (ρ i) = 0 then w i * e < 1 else e < orderOf (ρ i)) →
        ∀ n (x : D n), (σ n i ^ e) x = x → ∃ k ∈ powers i, (σ n i ^ k) x = x) ∧
      Tendsto (fun n => ∑ i, ∑ k ∈ powers i,
        ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0) := by
  choose powers valid cover using fun i => volume_short_ray_power_family (ρ i) (w i) (hw i)
  refine ⟨powers, valid, ?_, ?_⟩
  · intro i e he h n x hx
    exact cover i e he h (D n) (σ n i) x hx
  · apply powerMass_sum_zero
    intro i _
    apply powerMass_sum_zero
    intro k hk
    exact null i k (valid i k hk).2

end Q473Plus.Cad
