import Vol473RayJoin
import Vol473Coefficient
open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000
open scoped Classical

structure MarkedHilbertData {C : Type} (s : Finset C) (e deg : C → ℕ)
    (V : ℕ → Type) [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    (r : ℕ) (m : ℕ → ℕ) (weight : ℝ) where
  K : Type
  [fieldK : Field K]
  [algK : Algebra ℂ K]
  A : C → Type
  [ringA : ∀ x, CommRing (A x)]
  [algA : ∀ x, Algebra K (A x)]
  [finiteA : ∀ x, Module.Finite K (A x)]
  π : ∀ x, A x
  nil : ∀ x ∈ s, π x ^ e x = 0
  order : ∀ x ∈ s, ∀ j < e x, π x ^ j ≠ 0
  principal : ∀ x ∈ s, ∀ y : A x, ¬ IsUnit y → π x ∣ y
  residue : ∀ x ∈ s, finrank K (A x ⧸ Ideal.span ({π x} : Set (A x))) = deg x
  L : ℕ → Submodule ℂ K
  U : ℕ → Submodule ℂ K
  [finiteL : ∀ k, FiniteDimensional ℂ (L k)]
  [finiteU : ∀ k, FiniteDimensional ℂ (U k)]
  a : Polynomial ℝ
  ha : a.natDegree ≤ r
  t : ℕ
  lo : ∀ᶠ k in atTop, (finrank ℂ (L k) : ℝ) = a.eval ((m k : ℝ) - t)
  hi : ∀ᶠ k in atTop, (finrank ℂ (U k) : ℝ) = a.eval ((m k : ℝ) + t)
  frames : ∀ᶠ k in atTop,
    ∃ read : V k →ₗ[ℂ] (Fin (∑ x ∈ s, finrank K (A x)) → K),
      Function.Injective read ∧
      (∀ f : Fin (∑ x ∈ s, finrank K (A x)) → K,
        (∀ j, f j ∈ L k) → f ∈ LinearMap.range read) ∧
      (∀ v j, read v j ∈ U k)
  normal : ((r+1).factorial : ℝ) * a.coeff r = weight

open Fin.CommRing in
theorem tower_vol473_hilbert_limit {ι J : Type} [Fintype J]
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
    (data : ∀ n i, MarkedHilbertData (discMarked (ρ i) (eps i) (e n i))
      (e n i) (deg n i) (fun k => ↥(B n k i).sections) r m (weight i)) :
    0 < liminf (fun n => ENNReal.ofReal
      (sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t} /
        (Fintype.card (D n) : ℝ))) atTop := by
  refine tower_vol473_ray_limit (C := C) ρ eps pos σ null e deg d label u ζ
    primitive joint origin punctured stable rotate value fiber hm charts upper Z U hZ w x
    pull incl read unit compat hz rays hx B p degree hilbert b ind base inj t pole nz basis
    vanish emb q qdeg hilb bounded hc big weight ?_
  intro n i
  let Hdata := data n i
  letI := Hdata.fieldK
  letI := Hdata.algK
  letI := Hdata.ringA
  letI := Hdata.algA
  letI := Hdata.finiteA
  letI := Hdata.finiteL
  letI := Hdata.finiteU
  exact Q473Plus.Hilbert.marked_coefficient (V := fun k => ↥(B n k i).sections)
    (discMarked (ρ i) (eps i) (e n i)) (e n i) (deg n i) Hdata.K Hdata.A
    Hdata.π Hdata.nil Hdata.order Hdata.principal Hdata.residue Hdata.L Hdata.U
    r (p n i) Hdata.a (degree n i) Hdata.ha m hm Hdata.t (hilbert n i)
    Hdata.lo Hdata.hi Hdata.frames (weight i) Hdata.normal
end Q473Plus.Cad
