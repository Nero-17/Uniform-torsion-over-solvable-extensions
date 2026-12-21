import Q473VolumeGroupedCycles
import Q473VolumeSNCRayCoordinate
import Q473VolumeRayCoordinatePeak
import Q473VolumeRayConstructed
import Q473VolumeRestrictedRay
import Q473VolumeRayBaseOrders
import Q473VolumeConstructedBoundary
open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

open scoped Classical
open Fin.CommRing in
theorem volume_snc_grouped_zero_peak {ι J : Type} [Fintype J]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {G P : Type} [Group G] [Group P] (monodromy : G →* P)
    (action : ∀ n, G →* Equiv.Perm (D n))
    (free : ∀ g : G, monodromy g ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (action n g) 1).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {L : J → Type} [∀ i, CommGroup (L i)]
    (localLoop : ∀ i, L i →* G) (N : J → ℕ)
    (meridian : ∀ i, Fin (N i) → L i) (weight : ∀ i, Fin (N i) → ℕ)
    (loop : J → G)
    (snc : ∀ i, loop i = localLoop i (∏ j, meridian i j ^ (weight i j + 1)))
    (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (O : ∀ n i, C n i → Type) [∀ n i c, Fintype (O n i c)]
    (count : ∀ n i c, Fintype.card (O n i c) = deg n i c)
    (cycles : ∀ n i, (Σ c, O n i c × Fin (e n i c)) ≃ D n)
    (advance : ∀ n i c a j, action n (loop i) (cycles n i ⟨c,a,j⟩) = cycles n i ⟨c,a,j+1⟩)
    {r : ℕ} (hr : r = 0) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {X : ℕ → ∀ k, Resolution ι (m k)}
    {W : ℕ → Type} [∀ n, Field (W n)] [∀ n, Algebra ℂ (W n)]
    {v : ℕ → ℝ} (charts : ∀ n, RegularSectionCharts r m (X n) (W n) (v n))
    (upper : ∀ n, ∀ t : ℝ, v n < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t)
    (Z : ℕ → Scheme.{0}) [∀ n, AlgebraicGeometry.IsIntegral (Z n)]
    [∀ n, Algebra ℂ (Z n).functionField]
    {I : ℕ → Type} [∀ n, Finite (I n)]
    (U : ∀ n, I n → (Z n).Opens) [∀ n j, Nonempty (U n j)]
    [∀ n j, Algebra ℂ Γ(Z n, U n j)]
    (hZ : ∀ n j (z : ℂ), (Z n).germToFunctionField (U n j)
      (algebraMap ℂ Γ(Z n, U n j) z) = algebraMap ℂ (Z n).functionField z)
    (w : ∀ n, ℕ → I n → (Z n).functionFieldˣ)
    (x : ∀ n, J → ∀ j, Γ(Z n, U n j))
    {A : ℕ → ℕ → Type} [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    (chart : ∀ n k j, A n k →ₗ[ℂ] Γ(Z n, U n j))
    (generic : ∀ n k, A n k →ₗ[ℂ] (Z n).functionField)
    (matching : ∀ n k t j, genericSection (Z n) (U n) (w n k) j (hZ n j)
      (chart n k j t) = generic n k t)
    (hg : ∀ n k, Function.Injective (generic n k))
    [∀ n k j, IsNoetherianRing ((X n k).S j)]
    [∀ n k j, IsIntegrallyClosed ((X n k).S j)]
    (pull : ∀ n k, ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (m k) (x n))
      →ₗ[ℂ] (X n k).M)
    (incl : ∀ n, (Z n).functionField →+* W n)
    (read : ∀ n k, (X n k).M → W n)
    (unit : ∀ n, ℕ → (W n)ˣ)
    (compat : ∀ n k t, read n k (pull n k t) = (unit n k : W n) * incl n t.val)
    (hz : ∀ n k j, ((X n k).C j).z ((X n k).C j).a ≠ 0)
    (rays : ∀ n k j (P : Ideal ((X n k).S j)) [P.IsPrime], P.height ≤ 1 →

      let z := algebraMap ((X n k).S j) (Localization.AtPrime P) (((X n k).C j).z ((X n k).C j).a)
      IsUnit z ∨ ∃ (i : I n) (φ : Γ(Z n, U n i) →+* Localization.AtPrime P)
        (rep : ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (m k) (x n)) → A n k)
        (a l d N : ℕ) (coord : Fin N → Localization.AtPrime P) (v : Fin N → ℕ) (ε s : ℝ) (finite : Prop),
        (∀ t, generic n k (rep t) = t.val) ∧
        (∀ q, z ^ (a * v q) ∣ coord q) ∧ 0 < ε ∧ 0 < a ∧ 0 < s ∧
        (l : ℝ) = m k * ε ∧
        (finite → ε * ((∑ q, v q : ℕ) : ℝ) < 1 → (d : ℝ) * s = m k) ∧
        (∀ t, ((∏ q, coord q) ^ l * z ^ (d * a)) * φ (chart n k i (rep t)) ∣
          algebraMap ((X n k).S j) (Localization.AtPrime P) ((X n k).logChart j (pull n k t))) ∧
        (ε * ((∑ q, v q : ℕ) : ℝ) < 1 →
          (if finite then (a : ℝ) < s else ε * a * ((∑ q, v q : ℕ) : ℝ) < 1) →
          ∃ b, ∃ q : Fin N, 0 < v q ∧ coord q ∣ φ (x n b i)))
    (hx : ∀ n i j, x n i j ≠ 0)
    [∀ n i j, IsNoetherianRing (Fibre (x n i) j)]
    (B : ∀ n k i, BoundaryAtlas (chart n k) (x n i) (m k))
    [∀ n k i, FiniteDimensional ℂ (B n k i).sections]
    {K : Type} [Field K] [Algebra ℂ K]
    [∀ n, Algebra K ((Z n).functionField)] 
    {H : ℕ → Type} [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
    [∀ k, FiniteDimensional ℂ (H k)]
    {R S : ℕ → ℕ → Type}
    [∀ n k, AddCommGroup (R n k)] [∀ n k, Module ℂ (R n k)]
    [∀ n k, FiniteDimensional ℂ (R n k)]
    [∀ n k, AddCommGroup (S n k)] [∀ n k, Module ℂ (S n k)]
    [∀ n k, FiniteDimensional ℂ (S n k)]
    (b : ∀ n, D n → (Z n).functionField) (ind : ∀ n, LinearIndependent K (b n))
    (base : ∀ k, H k →ₗ[ℂ] K) (inj : ∀ k, Function.Injective (base k))
    (t : ∀ n k, H k →ₗ[ℂ] R n k) 
    (lift : ∀ n k, D n → (LinearMap.ker (t n k)) →ₗ[ℂ] A n k)
    (clear : ∀ n k i u, generic n k (lift n k i u) = base k u.val • b n i)
    (emb : ∀ n, ∀ᶠ k in atTop, ∃ f : R n k →ₗ[ℂ] S n k, Function.Injective f)
    (q : ℕ → Polynomial ℝ) (qdeg : ∀ n, (q n).natDegree ≤ r)
    (hilb : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (S n k) : ℝ) = (q n).eval (m k : ℝ))
    (T : ℕ → Type) [∀ k, AddCommGroup (T k)] [∀ k, Module ℂ (T k)]
    [∀ k, FiniteDimensional ℂ (T k)]
    (embed : ∀ᶠ k in atTop, ∃ f : H k →ₗ[ℂ] T k, Function.Injective f)
    (hp : Polynomial ℝ) (hd : hp.natDegree ≤ r + 1)
    (ht : ∀ᶠ k in atTop, (finrank ℂ (T k) : ℝ) = hp.eval (m k : ℝ))
    (positive : 0 < sInf {z : ℝ | ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (H k) ≤ z})
    (boundary : J → Polynomial ℝ)
    (bd : ∀ i, (boundary i).natDegree ≤ r)
    (length : ∀ n i, ∀ᶠ k in atTop,
      (finrank ℂ (B n k i).sections : ℝ) =
        ((Finset.univ.filter (fun y : D n => ((cycles n i).symm y).1 ∈
          discMarked (monodromy (loop i)) (eps i) (e n i))).card : ℝ) *
          (boundary i).eval (m k : ℝ)) :
    0 < liminf (fun n => ENNReal.ofReal
      (sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t} /
        (Fintype.card (D n) : ℝ))) atTop := by
  have null : ∀ i k, monodromy (loop i) ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (action n (loop i)) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0) := by
    intro i k hk
    let g := localLoop i (∏ j, meridian i j ^ ((weight i j + 1) * k))
    have eq : g = loop i ^ k := by
      rw [snc i, ← map_pow, ← Finset.prod_pow]
      simp only [g, pow_mul]
    have nontrivial : monodromy g ≠ 1 := by rwa [eq, map_pow]
    have lim := free g nontrivial
    rw [eq] at lim
    simpa only [map_pow, fixedSheets, pow_one] using lim
  let reindex := fun n i c =>
    (Equiv.prodComm (Fin (e n i c)) (Fin (deg n i c))).trans
      (Equiv.prodCongr (Fintype.equivFinOfCardEq (count n i c)).symm
        (Equiv.refl (Fin (e n i c))))
  let E : ∀ n i, (Σ c, Fin (e n i c) × Fin (deg n i c)) ≃ D n :=
    fun n i => (Equiv.sigmaCongrRight (reindex n i)).trans (cycles n i)
  have step : ∀ n i c j k, action n (loop i) (E n i ⟨c,j,k⟩) = E n i ⟨c,j+1,k⟩ := by
    intro n i c j k
    exact advance n i c ((Fintype.equivFinOfCardEq (count n i c)).symm k) j
  have grouped := volume_grouped_cycle_mass (C := C) (fun i => monodromy (loop i))
    eps pos (fun n i => action n (loop i)) null e deg O count cycles advance
  refine volume_snc_ray_coordinate_peak (C := C) monodromy action free localLoop N
    meridian weight loop snc eps pos e deg E step hm charts upper Z U hZ w x chart
    generic matching hg pull incl read unit compat hz rays hx B b ind base inj t lift
    clear emb q qdeg hilb T embed hp hd ht positive boundary bd
    (fun n i => (Finset.univ.filter (fun y : D n => ((cycles n i).symm y).1 ∈
      discMarked (monodromy (loop i)) (eps i) (e n i))).card)
    grouped.1 (fun _ _ => 0) ?_ ?_
  · intro n i
    simp [hr]
  · intro n i
    simpa only [Polynomial.eval_zero, add_zero] using length n i

#print axioms volume_snc_grouped_zero_peak
end Q473Plus.Cad

