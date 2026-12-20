import TowerVol24Rank
import TowerVol24Error
open Filter Module Topology
namespace Q473Plus.Cad

theorem tower_vol24_pullback_growth {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (r : ℕ) {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {K : Type} [Field K] [Algebra ℂ K]
    {W : ℕ → Type} [∀ n, Field (W n)] [∀ n, Algebra K (W n)] [∀ n, Algebra ℂ (W n)]
    {H : ℕ → Type} [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
    [∀ k, FiniteDimensional ℂ (H k)]
    {Sec R S : ℕ → ℕ → Type}
    [∀ n k, AddCommGroup (Sec n k)] [∀ n k, Module ℂ (Sec n k)]
    [∀ n k, FiniteDimensional ℂ (Sec n k)]
    [∀ n k, AddCommGroup (R n k)] [∀ n k, Module ℂ (R n k)]
    [∀ n k, FiniteDimensional ℂ (R n k)]
    [∀ n k, AddCommGroup (S n k)] [∀ n k, Module ℂ (S n k)]
    [∀ n k, FiniteDimensional ℂ (S n k)]
    (b : ∀ n, D n → W n) (ind : ∀ n, LinearIndependent K (b n))
    (base : ∀ k, H k →ₗ[ℂ] K) (inj : ∀ k, Function.Injective (base k))
    (t : ∀ n k, H k →ₗ[ℂ] R n k) (generic : ∀ n k, Sec n k →ₗ[ℂ] W n)
    (lift : ∀ n k, D n → (LinearMap.ker (t n k)) →ₗ[ℂ] Sec n k)
    (clear : ∀ n k i u, generic n k (lift n k i u) = base k u.val • b n i)
    (emb : ∀ n, ∀ᶠ k in atTop, ∃ f : R n k →ₗ[ℂ] S n k, Function.Injective f)
    (q : ℕ → Polynomial ℝ) (deg : ∀ n, (q n).natDegree ≤ r)
    (hilb : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (S n k) : ℝ) = (q n).eval (m k : ℝ))
    {c : ℝ} {sub : ℕ → ℕ} (hs : StrictMono sub)
    (peak : Tendsto (fun j => ((r+1).factorial : ℝ) /
      (m (sub j) : ℝ)^(r+1) * finrank ℂ (H (sub j))) atTop (𝓝 c)) :
    ∀ n a, a < (Fintype.card (D n) : ℝ) * c → ∀ N : ℕ, ∃ k ≥ N,
      a < ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (Sec n k) := by
  refine tower_vol24_growth hm r (fun n => Fintype.card (D n))
    (fun _ => Fintype.card_pos) (fun k => finrank ℂ (H k))
    (fun n k => finrank ℂ (Sec n k)) c sub hs peak
    (fun n k => Fintype.card (D n) * finrank ℂ (R n k)) ?_
    (tower_vol24_error hm r (fun n => Fintype.card (D n)) R S emb q deg hilb)
  intro n
  exact Eventually.of_forall fun k => tower_vol24_rank (b n) (ind n) (base k)
    (inj k) (t n k) (generic n k) (lift n k) (clear n k)

#print axioms tower_vol24_pullback_growth
end Q473Plus.Cad
