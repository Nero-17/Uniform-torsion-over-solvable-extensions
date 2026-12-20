import TowerVol24FixedCover
import TowerVol24Clear
import TowerVol24HeightOne
import TowerVol24Big
import TowerVol24Roots
import TowerVol24Extension
import TowerVol24EulerLength
open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

open scoped Classical
open Fin.CommRing in
theorem tower_vol24_coordinate_limit {ι J : Type} [Fintype J]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {P : Type} [Group P] (ρ : J → P) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (ζ : ∀ n i, C n i → ℂ) (primitive : ∀ n i a, IsPrimitiveRoot (ζ n i a) (e n i a))
    (tag : ∀ n i, D n → Σ a, Fin (deg n i a)) (z : ∀ n, J → D n → ℂ)
    (root : ∀ n i s, z n i s ^ e n i (tag n i s).1 = 1)
    (unique : ∀ n i s u, tag n i s = tag n i u → z n i s = z n i u → s = u)
    (unit : ∀ n i a (k : Fin (deg n i a)), ∃ s, tag n i s = ⟨a,k⟩ ∧ z n i s = 1)
    (fixed : ∀ n i s, tag n i (σ n i s) = tag n i s)
    (rotate : ∀ n i s, z n i (σ n i s) = ζ n i (tag n i s).1 * z n i s)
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
    [∀ n k j, IsNoetherianRing ((X n k).S j)] [∀ n k j, IsIntegrallyClosed ((X n k).S j)]
    (pull : ∀ n k, ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (m k) (x n)) →ₗ[ℂ] (X n k).M)
    {F : ℕ → Type} [∀ n, Field (F n)] (incl : ∀ n, (Z n).functionField →+* F n)
    (read : ∀ n k, (X n k).M → F n) (un : ∀ n, ℕ → (F n)ˣ)
    (compat : ∀ n k t, read n k (pull n k t) = (un n k : F n) * incl n t.val)
    (hz : ∀ n k j, ((X n k).C j).z ((X n k).C j).a ≠ 0)
    (center : ∀ n k, (X n k).J → I n)
    (coord : ∀ n k j, Γ(Z n, U n (center n k j)) →+* (X n k).S j)
    (transition : ∀ n k (y : ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (m k) (x n))) j a,
      genericSection (Z n) (U n) (w n k) (center n k j) (hZ n (center n k j)) a = y.val →
      (X n k).logChart j (pull n k y) = ((X n k).C j).multiplier * coord n k j a)
    (mark : ∀ n k j h, ((X n k).D j).selected → ∃ i,
      Associated (coord n k j (x n i (center n k j)))
        ((X n k).pullRing j ((X n k).x (((X n k).D j).label h) ((X n k).center j))))
    (hx : ∀ n i j, x n i j ≠ 0)
    [∀ n i j, IsNoetherianRing (Fibre (x n i) j)]
    (B : ∀ n k i, BoundaryAtlas (chart n k) (x n i) (m k))
    [∀ n k i, FiniteDimensional ℂ (B n k i).sections]
    {L : J → Type} [∀ i, Field (L i)]
    (layers : ∀ n i a, TowerDVRLayers (L i) (e n i a) (deg n i a))
    (q0 : J → Polynomial ℝ) (rem : ℕ → J → Polynomial ℝ) (chi : ℕ → J → ℕ → ℝ)
    (support : ∀ i, (q0 i).natDegree ≤ r)
    (lower : ∀ n i, (rem n i).degree < (r : WithBot ℕ))
    (expansion : ∀ n i t, chi n i t =
      ((∑ a ∈ discMarked (ρ i) (eps i) (e n i),
        finrank (L i) ((layers n i a).truncation (e n i a)) : ℕ) : ℝ) *
        (q0 i).eval (t : ℝ) + (rem n i).eval (t : ℝ))
    (serre : ∀ n i, ∀ᶠ k in atTop, (finrank ℂ (B n k i).sections : ℝ) = chi n i (m k))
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
    [∀ n, IsScalarTower ℂ K (Z n).functionField]
    (den : ∀ n, ℕ → I n → (Z n).functionField)
    (atlas : ∀ n k y, (∀ j, ∃ a : Γ(Z n, U n j),
      y = (w n k j : (Z n).functionField) * (Z n).germToFunctionField (U n j) a) →
      y ∈ LinearMap.range (generic n k))
    (divides : ∀ n k (u : LinearMap.ker (t n k)) j, ∃ a : Γ(Z n, U n j),
      algebraMap K (Z n).functionField (base k u.val) =
        den n k j * (Z n).germToFunctionField (U n j) a)
    (regular : ∀ n k i j, ∃ a : Γ(Z n, U n j), den n k j * b n i =
      (w n k j : (Z n).functionField) * (Z n).germToFunctionField (U n j) a)
    (emb : ∀ n, ∀ᶠ k in atTop, ∃ f : R n k →ₗ[ℂ] S n k, Function.Injective f)
    (q : ℕ → Polynomial ℝ) (qdeg : ∀ n, (q n).natDegree ≤ r)
    (hilb : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (S n k) : ℝ) = (q n).eval (m k : ℝ))
    {I0 : Type} [Fintype I0] [Nonempty I0]
    {Up Twist Loss Ample Target : ℕ → Type}
    [∀ k, AddCommGroup (Up k)] [∀ k, Module ℂ (Up k)] [∀ k, FiniteDimensional ℂ (Up k)]
    [∀ k, AddCommGroup (Twist k)] [∀ k, Module ℂ (Twist k)] [∀ k, FiniteDimensional ℂ (Twist k)]
    [∀ k, AddCommGroup (Loss k)] [∀ k, Module ℂ (Loss k)] [∀ k, FiniteDimensional ℂ (Loss k)]
    [∀ k, AddCommGroup (Ample k)] [∀ k, Module ℂ (Ample k)] [∀ k, FiniteDimensional ℂ (Ample k)]
    [∀ k, AddCommGroup (Target k)] [∀ k, Module ℂ (Target k)] [∀ k, FiniteDimensional ℂ (Target k)]
    (coordinates : ∀ k, Up k →ₗ[ℂ] (I0 → Twist k))
    (hi : ∀ k, Function.Injective (coordinates k))
    (restrict : ∀ k, Twist k →ₗ[ℂ] Loss k)
    (untwist : ∀ k, LinearMap.ker (restrict k) →ₗ[ℂ] H k)
    (hu : ∀ k, Function.Injective (untwist k))
    (includeLoss : ∀ᶠ k in atTop, ∃ f : Loss k →ₗ[ℂ] Target k, Function.Injective f)
    (includeH : ∀ᶠ k in atTop, ∃ f : H k →ₗ[ℂ] Ample k, Function.Injective f)
    (pLoss pH : Polynomial ℝ)
    (degLoss : pLoss.natDegree ≤ r) (degH : pH.natDegree ≤ r+1)
    (hilbLoss : ∀ᶠ k in atTop, (finrank ℂ (Target k) : ℝ) = pLoss.eval (m k : ℝ))
    (hilbH : ∀ᶠ k in atTop, (finrank ℂ (Ample k) : ℝ) = pH.eval (m k : ℝ))
    {c : ℝ} (hc : 0 < c) (big : ∃ᶠ k in atTop,
      c ≤ ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (Up k))
    : 0 < liminf (fun n => ENNReal.ofReal
      (sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t} /
        (Fintype.card (D n) : ℝ))) atTop := by
  have localTest := fun n k => tower_vol24_height_one (X n k) (Z n) (U n) (hZ n)
    (w n k) (x n) (pull n k) (center n k) (coord n k) (transition n k) (mark n k)
  choose lift clear using fun n k => tower_vol24_clear (b n) (base k) (t n k)
    (generic n k) (hg n k) (A := fun j => ↥(Γ(Z n, U n j)))
    (fun j => ((Z n).germToFunctionField (U n j)).hom)
    (fun j => (w n k j : (Z n).functionField)) (den n k)
    (atlas n k) (divides n k) (regular n k)
  exact tower_vol24_fixed_cover_limit ρ eps pos σ null e deg ζ primitive tag z root unique unit
    fixed rotate hm charts upper Z U hZ w x chart generic matching hg pull incl read un
    compat hz localTest hx B layers q0 rem chi support lower expansion serre
    b ind base inj t lift clear emb q qdeg hilb coordinates hi restrict untwist hu
    includeLoss includeH pLoss pH degLoss degH hilbLoss hilbH hc big

#print axioms tower_vol24_coordinate_limit
end Q473Plus.Cad
