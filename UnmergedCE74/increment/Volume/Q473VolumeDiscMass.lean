import TowerBranches
import TowerVol24Lead

open Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

theorem volume_disc_mass_drop {P C : Type} [Group P] [Fintype C]
    (t : P) (ε length : ℚ) (short : ε * length < 1)
    (ray : C → Ray) (e deg : C → ℕ)
    (hl : ∀ c, (ray c).length = length) (he : ∀ c, (ray c).e = e c)
    (hf : ∀ c, (ray c).finiteRay ↔ orderOf t ≠ 0)
    (ho : ∀ c, (ray c).finiteRay → (ray c).order = orderOf t)
    (r : ℕ) (p q : Polynomial ℝ) (piece : C → Polynomial ℝ)
    (split : p = ∑ c ∈ Finset.univ.filter (fun c => (ray c).marked ε), piece c)
    (lower : ∀ c, (ray c).marked ε →
      (piece c - Polynomial.C ((e c * deg c : ℕ) : ℝ) * q).degree < (r : WithBot ℕ)) :
    (p - Polynomial.C
      ((∑ c ∈ discMarked t ((ε * length : ℚ) : ℝ) e, e c * deg c : ℕ) : ℝ) *
        q).degree < (r : WithBot ℕ) := by
  rw [← short_branch_marking t ε length short ray e hl he hf ho, split,
    Nat.cast_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  suffices h : ∀ s : Finset C, (∀ c ∈ s, (ray c).marked ε) →
      (∑ c ∈ s, (piece c - Polynomial.C ((e c * deg c : ℕ) : ℝ) * q)).degree <
        (r : WithBot ℕ) from
    h _ (fun _ hc => (Finset.mem_filter.mp hc).2)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert a s ha ih =>
    intro hs
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (lower a (hs a (Finset.mem_insert_self _ _)))
        (ih (fun c hc => hs c (Finset.mem_insert_of_mem hc))))

#print axioms volume_disc_mass_drop
end Q473Plus.Cad
