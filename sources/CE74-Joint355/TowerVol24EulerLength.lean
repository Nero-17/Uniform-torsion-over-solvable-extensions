import TowerVol24Euler
import TowerVol24Length

open Filter Module
namespace Q473Plus.Cad

theorem tower_vol24_euler_length {K : Type} [Field K] {C : Type}
    (s : Finset C) (e deg : C → ℕ)
    (D : ∀ x, TowerDVRLayers K (e x) (deg x))
    (r : ℕ) (q remainder : Polynomial ℝ) (weight : ℝ)
    (m sections : ℕ → ℕ) (chi : ℕ → ℝ)
    (support : q.natDegree ≤ r)
    (lower : remainder.degree < (r : WithBot ℕ))
    (expansion : ∀ t : ℕ, chi t =
      ((∑ x ∈ s, finrank K ((D x).truncation (e x)) : ℕ) : ℝ) *
        q.eval (t : ℝ) + remainder.eval (t : ℝ))
    (serre : ∀ᶠ k in atTop, (sections k : ℝ) = chi (m k))
    (normal : ((r+1).factorial : ℝ) * q.coeff r = weight) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧
      (∀ᶠ k in atTop, (sections k : ℝ) = p.eval (m k : ℝ)) ∧
      ((r+1).factorial : ℝ) * p.coeff r =
        weight * ((∑ x ∈ s, e x * deg x : ℕ) : ℝ) :=
  tower_vol24_euler s e deg r q remainder _ weight m sections chi
    support lower expansion serre (tower_dvr_marked_length s e deg D) normal

#print axioms tower_vol24_euler_length
end Q473Plus.Cad
