import Vol473Actual
import Vol473OrderJoin
open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

open scoped Classical
def Vol473RayChart
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    {J ι : Type} (W : J → Z.Opens) [∀ j, Nonempty (W j)] [∀ j, Algebra ℂ Γ(Z, W j)]
    (hZ : ∀ j (c : ℂ), Z.germToFunctionField (W j) (algebraMap ℂ Γ(Z, W j) c) =
      algebraMap ℂ Z.functionField c)
    (w : J → Z.functionFieldˣ) (m : ℕ) (equations : ι → ∀ j, Γ(Z, W j))
    {R : Type*} [CommRing R]
    (z : R) (f : ↥(markedCoefficientSpace Z W hZ w m equations) → R) : Prop :=
  IsUnit z ∨ ∃ (j : J) (φ : Γ(Z, W j) →+* R) (e l d : ℕ) (ε s : ℝ)
    (finite marked : Prop) (N : ℕ) (x : Fin N → R) (v : Fin N → ℕ) (u : R),
    0 < ε ∧ 1 ≤ (e : ℝ) ∧ 0 < s ∧
    (∀ i, z ^ (e * v i) ∣ x i) ∧
    ((l : ℝ) = m * ε) ∧
    (finite → ε * ((∑ i, v i : ℕ) : ℝ) < 1 →
      (d : ℝ) * s = m ∧ z ^ e ∣ u) ∧
    (marked → ∃ i, z ^ e ∣ φ (equations i j)) ∧
    (ε * ((∑ i, v i : ℕ) : ℝ) < 1 →
      (if finite then (e : ℝ) < s else ε * e * ((∑ i, v i : ℕ) : ℝ) < 1) → marked) ∧
    (∀ (t : ↥(markedCoefficientSpace Z W hZ w m equations)) r, genericSection Z W w j (hZ j) r = t.val →
      (∏ i, x i) ^ l * u ^ d * φ r ∣ f t)

open Fin.CommRing in
theorem tower_vol473_ray_limit {ι J : Type} [Fintype J]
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
      Vol473RayChart (Z n) (U n) (hZ n) (w n k) (m k) (x n) (algebraMap ((X n k).S j) (Localization.AtPrime P)
        (((X n k).C j).z ((X n k).C j).a))
        (fun t => algebraMap ((X n k).S j) (Localization.AtPrime P)
          ((X n k).logChart j (pull n k t))))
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
  refine tower_vol473_order_limit (C := C) ρ eps pos σ null e deg d label u ζ
    primitive joint origin punctured stable rotate value fiber hm charts upper Z U hZ w x
    pull incl read unit compat hz ?_ hx B p degree hilbert b ind base inj t pole nz basis
    vanish emb q qdeg hilb bounded hc big weight coefficient
  intro n k j P hp hP
  rcases rays n k j P hP with hu | ⟨i, φ, E, l, D, ε, s, fin, mark, N, a, V, c,
    hε, he, hs, ray, clear, short, branch, rule, chart⟩
  · exact .inl hu
  · exact vol473OrderOfMarkedSections (Z n) (U n) (hZ n) (w n k) (m k) (x n) i
      φ _ _ E l D ε s fin mark hε he hs a V c ray clear short branch rule chart
end Q473Plus.Cad
