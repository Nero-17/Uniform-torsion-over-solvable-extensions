import Q473VolumeRegularPeak
import Q473VolumeBranchDrop
import Q473VolumeBranchZero
open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

open scoped Classical
inductive ZeroBoundaryWitness {P C : Type} [Group P] [Fintype C]
    (t : P) (ε length : ℚ) (e0 deg0 : C → ℕ) (p q : Polynomial ℝ) : Prop where
  | mk {K : Type} [Field K]
    (ray : C → Ray) 
    (hl : ∀ c, (ray c).length = length) (he : ∀ c, (ray c).e = e0 c)
    (hf : ∀ c, (ray c).finiteRay ↔ orderOf t ≠ 0)
    (ho : ∀ c, (ray c).finiteRay → (ray c).order = orderOf t)
    (marked : Finset C) (identify : ∀ c, c ∈ marked ↔ (ray c).marked ε)
    (V : ↥marked → ℕ → Type) [∀ c j, AddCommGroup (V c j)]
    [∀ c j, Module K (V c j)] [∀ c j, FiniteDimensional K (V c j)]
    (L : ↥marked → Type) [∀ c, Field (L c)] [∀ c, Algebra K (L c)]
    [∀ c, FiniteDimensional K (L c)]
    (resdeg : ∀ c, finrank K (L c) = deg0 c.val)
    (zero : ∀ c, finrank K (V c 0) = 0)
    (residue : ∀ c j, j < e0 c.val → V c (j+1) →ₗ[K] L c)
    (onto : ∀ c j h, Function.Surjective (residue c j h))
    (kernel : ∀ c j h, LinearMap.ker (residue c j h) ≃ₗ[K] V c j)
    {F : Type} [AddCommGroup F] [Module K F]
    (factors : F ≃ₗ[K] (∀ c : ↥marked, V c (e0 c.val)))
    (point : ℝ) (sections : p.eval point = (finrank K F : ℝ) * q.eval point) :
    ZeroBoundaryWitness t ε length e0 deg0 p q

open Fin.CommRing in
theorem volume_all_branch_peak_limit {ι J : Type} [Fintype J]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {P : Type} [Group P] (ρ : J → P) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (E : ∀ n i, (Σ x, Fin (e n i x) × Fin (deg n i x)) ≃ D n)
    (step : ∀ n i x j k, σ n i (E n i ⟨x,j,k⟩) = E n i ⟨x,j+1,k⟩)
    {r : ℕ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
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
    (orders : ∀ n k j (P : Ideal ((X n k).S j)) [P.IsPrime], P.height ≤ 1 →
      vol473LocalOrder (algebraMap ((X n k).S j) (Localization.AtPrime P)
        (((X n k).C j).z ((X n k).C j).a))
        (fun t => algebraMap ((X n k).S j) (Localization.AtPrime P)
          ((X n k).logChart j (pull n k t))) (m k))
    (hx : ∀ n i j, x n i j ≠ 0)
    [∀ n i j, IsNoetherianRing (Fibre (x n i) j)]
    (B : ∀ n k i, BoundaryAtlas (chart n k) (x n i) (m k))
    [∀ n k i, FiniteDimensional ℂ (B n k i).sections]
    (p : ℕ → J → Polynomial ℝ) (degree : ∀ n i, (p n i).natDegree ≤ r)
    (hilbert : ∀ n i, ∀ᶠ k in atTop, (finrank ℂ (B n k i).sections : ℝ) = (p n i).eval (m k : ℝ))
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

    (ε : ℚ) (len : J → ℚ) (short : ∀ i, ε * len i < 1)
    (weight : ∀ i, eps i = ((ε * len i : ℚ) : ℝ))
    (zeroData : r = 0 → ∀ n i, ZeroBoundaryWitness (ρ i) ε (len i) (e n i) (deg n i) (p n i) (boundary i))
    (bdeg : ∀ i, (boundary i).natDegree ≤ r)
    (data : ∀ s : ℕ, r = s + 1 → ∀ n i, ∃ (ray : C n i → Ray) (piece : C n i → Polynomial ℝ)
      (up : C n i → ℕ → ℕ) (down : ℕ → ℕ) (L : C n i → ℝ),
      (∀ c, (ray c).length = len i) ∧ (∀ c, (ray c).e = e n i c) ∧
      (∀ c, (ray c).finiteRay ↔ orderOf (ρ i) ≠ 0) ∧
      (∀ c, (ray c).finiteRay → (ray c).order = orderOf (ρ i)) ∧
      p n i = (∑ c ∈ Finset.univ.filter (fun c => (ray c).marked ε), piece c) ∧
      (∀ c, (ray c).marked ε → (piece c).natDegree ≤ r) ∧
      (boundary i).natDegree ≤ r ∧
      (∀ c, (ray c).marked ε → ∀ᶠ k in atTop,
        (up c k : ℝ) = (piece c).eval (m k : ℝ)) ∧
      (∀ᶠ k in atTop, (down k : ℝ) = (boundary i).eval (m k : ℝ)) ∧
      (∀ c, (ray c).marked ε → ∀ᶠ k in atTop,
        |(up c k : ℝ) - ((e n i c * deg n i c : ℕ) : ℝ) * down k| ≤
          ((e n i c * deg n i c : ℕ) : ℝ) * (L c * (m k : ℝ)^s))) :
    0 < liminf (fun n => ENNReal.ofReal
      (sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t} /
        (Fintype.card (D n) : ℝ))) atTop := by
  refine volume_regular_peak_limit (C := C) ρ eps pos σ null e deg E step hm
    charts upper Z U hZ w x chart generic matching hg pull incl read unit compat hz orders hx B
    p degree hilbert b ind base inj t lift clear emb q qdeg hilb T embed hp hd ht positive boundary ?_
  intro n i
  rw [weight i]
  cases r with
  | zero =>
    cases zeroData rfl n i with
    | @mk K₀ instK ray hl he hf ho marked identify V instVA instVM instVF L instLF instLA instLD resdeg zero residue onto kernel F instFA instFM factors point sections =>
      exact (volume_branch_zero_drop (K := K₀) (ρ i) ε (len i) (short i) ray (e n i) (deg n i)
        hl he hf ho marked identify V L resdeg zero residue onto kernel factors
        (p n i) (boundary i) point (degree n i) (bdeg i) sections).2
  | succ s =>
    obtain ⟨ray, piece, up, down, L, hl, he, hf, ho, split, hdg, hq, hu, hb, err⟩ := data s rfl n i
    exact volume_branch_drop (ρ i) ε (len i) (short i) ray (e n i) (deg n i)
      hl he hf ho s (p n i) (boundary i) piece split hm up down L hdg hq hu hb err

#print axioms volume_all_branch_peak_limit
end Q473Plus.Cad

