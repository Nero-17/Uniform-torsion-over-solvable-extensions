import CE74TowerVolume53
import Vol473Disc
import Vol473Card
import Vol473Section
import Vol473Lift

open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

open scoped Classical
section
variable (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    {I : Type} (U : I → Z.Opens) [∀ j, Nonempty (U j)]
    [∀ j, Algebra ℂ Γ(Z, U j)]
    (w : I → Z.functionFieldˣ)
    (hZ : ∀ j (z : ℂ), Z.germToFunctionField (U j) (algebraMap ℂ Γ(Z, U j) z) =
      algebraMap ℂ Z.functionField z)
noncomputable abbrev vol473Space : Submodule ℂ Z.functionField :=
  ⨅ j, LinearMap.range (genericSection Z U w j (hZ j))
noncomputable def vol473Chart :=
  Classical.choose (sectionChartsOfGenericRange Z U w hZ (vol473Space Z U w hZ) le_rfl)
end
open Fin.CommRing in
theorem tower_vol473_local_limit {ι J : Type} [Fintype J]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {P : Type} [Group P] (ρ : J → P) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (d : ∀ n i x, Fin (deg n i x) → D n)
    (label : ∀ n i, D n → Σ x, Fin (deg n i x))
    (u : ∀ n, J → D n → ℂ) (ζ : ∀ n i, C n i → ℂ)
    (primitive : ∀ n i x, IsPrimitiveRoot (ζ n i x) (e n i x))
    (joint : ∀ n i, Function.Injective (fun a => (label n i a, u n i a)))
    (origin : ∀ n i x k, label n i (d n i x k) = ⟨x,k⟩)
    (punctured : ∀ n i x k, u n i (d n i x k) ≠ 0)
    (stable : ∀ n i a, label n i (σ n i a) = label n i a)
    (rotate : ∀ n i a, u n i (σ n i a) = ζ n i (label n i a).1 * u n i a)
    (value : ∀ n i, (Σ x, Fin (deg n i x)) → ℂ)
    (fiber : ∀ n i a, u n i a ^ e n i (label n i a).1 = value n i (label n i a))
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
    [∀ n k, FiniteDimensional ℂ ↥(vol473Space (Z n) (U n) (w n k) (hZ n))]
    (extension : ∀ n k, ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (m k) (x n))
      →ₗ[ℂ] (X n k).regular)
    (he : ∀ n k, Function.Injective (extension n k))
    (hx : ∀ n i j, x n i j ≠ 0)
    [∀ n i j, IsNoetherianRing (Fibre (x n i) j)]
    (B : ∀ n k i, BoundaryAtlas (vol473Chart (Z n) (U n) (w n k) (hZ n)) (x n i) (m k))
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
    [∀ n, IsScalarTower ℂ K (Z n).functionField]
    (pole : ∀ n, I n → (Z n).functionField)
    (nz : ∀ n j, pole n j ≠ 0)
    (basis : ∀ n i j, pole n j * b n i ∈ sectionRegularRing (Z n) (U n j) (hZ n j))
    (vanish : ∀ n k (a : LinearMap.ker (t n k)) j,
      ((↑(w n k j) : (Z n).functionField)⁻¹ *
       algebraMap K (Z n).functionField (base k a.val)) / pole n j ∈
       sectionRegularRing (Z n) (U n j) (hZ n j))
    (emb : ∀ n, ∀ᶠ k in atTop, ∃ f : R n k →ₗ[ℂ] S n k, Function.Injective f)
    (q : ℕ → Polynomial ℝ) (qdeg : ∀ n, (q n).natDegree ≤ r)
    (hilb : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (S n k) : ℝ) = (q n).eval (m k : ℝ))
    (bounded : ∃ M : ℝ, ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (H k) ≤ M)
    {c : ℝ} (hc : 0 < c) (big : ∀ N : ℕ, ∃ k ≥ N,
      c ≤ ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (H k))
    (weight : J → ℝ)
    (coefficient : ∀ n i, ((r+1).factorial : ℝ) * (p n i).coeff r = weight i *
      ((∑ x ∈ discMarked (ρ i) (eps i) (e n i), e n i x * deg n i x : ℕ) : ℝ)) :
    0 < liminf (fun n => ENNReal.ofReal
      (sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t} /
        (Fintype.card (D n) : ℝ))) atTop := by
  have rot := fun n i => CEVolume.discRotationData (σ n i) (e n i) (deg n i)
    (d n i) (label n i) (u n i) (ζ n i) (primitive n i) (joint n i) (origin n i)
    (punctured n i) (stable n i) (rotate n i)
  have card := fun n i => CEVolume.discRotationCard (σ n i) (e n i) (deg n i)
    (d n i) (label n i) (u n i) (ζ n i) (primitive n i) (joint n i) (origin n i)
    (punctured n i) (stable n i) (rotate n i) (value n i) (fiber n i)
  have spec := fun n k => Classical.choose_spec (sectionChartsOfGenericRange
    (Z n) (U n) (w n k) (hZ n) (vol473Space (Z n) (U n) (w n k) (hZ n)) le_rfl)
  choose lift clear using fun n k => liftOfPoleCharts (base k) (t n k)
    (vol473Space (Z n) (U n) (w n k) (hZ n)).subtype (spec n k).2.1 (b n)
    (fun j => sectionRegularRing (Z n) (U n j) (hZ n j))
    (fun j => (↑(w n k j) : (Z n).functionField)⁻¹) (pole n) (nz n)
    (sectionGlueOfGenericRange (Z n) (U n) (w n k) (hZ n)) (basis n) (vanish n k)
  exact tower_vol53_disc_limit (C := C) ρ eps pos σ null e deg d
    (fun n i => (rot n i).1) (fun n i => (rot n i).2.1) (fun n i => (rot n i).2.2)
    card hm charts upper Z U hZ w x
    (fun n k => vol473Chart (Z n) (U n) (w n k) (hZ n))
    (fun n k => (vol473Space (Z n) (U n) (w n k) (hZ n)).subtype)
    (fun n k => (spec n k).1) (fun n k => (spec n k).2.1)
    extension he hx B p degree hilbert
    b ind base inj t lift clear emb q qdeg hilb bounded hc big weight coefficient
end Q473Plus.Cad
