import Q473VolumePushDrop
import Q473VolumeDiscMass
import TowerBranches
import TowerVol24Lead

open Q473Plus.Volume Q473Plus.Volume.Cartier
open Filter
open scoped Classical
namespace Q473Plus.Cad

theorem volume_branch_drop {P C : Type} [Group P] [Fintype C]
    (t : P) (ε length : ℚ) (short : ε * length < 1)
    (ray : C → Ray) (e deg : C → ℕ)
    (hl : ∀ c, (ray c).length = length) (he : ∀ c, (ray c).e = e c)
    (hf : ∀ c, (ray c).finiteRay ↔ orderOf t ≠ 0)
    (ho : ∀ c, (ray c).finiteRay → (ray c).order = orderOf t)
    (r : ℕ) (p q : Polynomial ℝ) (piece : C → Polynomial ℝ)
    (split : p = ∑ c ∈ Finset.univ.filter (fun c => (ray c).marked ε), piece c)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (up : C → ℕ → ℕ) (base : ℕ → ℕ) (B : C → ℝ)
    (hp : ∀ c, (ray c).marked ε → (piece c).natDegree ≤ r + 1)
    (hq : q.natDegree ≤ r + 1)
    (hu : ∀ c, (ray c).marked ε → ∀ᶠ k in atTop,
      (up c k : ℝ) = (piece c).eval (m k : ℝ))
    (hb : ∀ᶠ k in atTop, (base k : ℝ) = q.eval (m k : ℝ))
    (err : ∀ c, (ray c).marked ε → ∀ᶠ k in atTop,
      |(up c k : ℝ) - ((e c * deg c : ℕ) : ℝ) * base k| ≤
        ((e c * deg c : ℕ) : ℝ) * (B c * (m k : ℝ)^r)) :
    (p - Polynomial.C
      ((∑ c ∈ discMarked t ((ε * length : ℚ) : ℝ) e, e c * deg c : ℕ) : ℝ) *
        q).degree < ((r + 1 : ℕ) : WithBot ℕ) := by
  refine volume_disc_mass_drop t ε length short ray e deg hl he hf ho
    (r + 1) p q piece split ?_
  intro c marked
  exact volume_push_hilbert_drop hm (piece c) q r (e c * deg c) (B c)
    (hp c marked) hq (up c) base (hu c marked) hb (err c marked)

#print axioms volume_branch_drop
end Q473Plus.Cad
