import Q473VolumeClosedHU
import Q473VolumeStageHU
open MeasureTheory
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
open Fin.CommRing in
theorem volume_hu_envelope {J : Type} [Fintype J]
    (Q : ℕ) (hQ : 0 < Q)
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
    (hx : ∀ n i j, x n i j ≠ 0)
    [∀ n i j, IsNoetherianRing (Fibre (x n i) j)]
    (B : ∀ n k i, BoundaryAtlas (chart n k) (x n i) (Q*k))
    [∀ n k i, FiniteDimensional ℂ (B n k i).sections]
    (r : ℕ) (q : J → Polynomial ℝ) (bd : ∀ i, (q i).natDegree ≤ r)
    (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (q i).coeff r = intersection i)
    {Δ Mon Loop : Type} [Group Δ] [Group Mon] [Group Loop]
    [TopologicalSpace Δ] [IsTopologicalGroup Δ]
    (tower : ℕ → Subgroup Δ) (down : Antitone tower)
    (H₀ : Subgroup Δ) (U₀ : ℕ → Subgroup Δ) (compactH : IsCompact (H₀ : Set Δ))
    (downU : Antitone U₀) (closedU : ∀ n, IsClosed (U₀ n : Set Δ))
    (sepU : ∀ x : Δ, (∀ n, x ∈ U₀ n) → x = 1)
    (memHU : ∀ n x, x ∈ tower n ↔ ∃ h ∈ H₀, h⁻¹ * x ∈ U₀ n)
    (idx : ∀ n, 0 < (tower n).index) (b : ℕ)
    [∀ n, Fintype ((tower b) ⧸ (tower n).comap (tower b).subtype)]
    (ho : ∀ n, IsOpen ((tower n).comap (tower b).subtype : Set (tower b)))
    [MeasurableSpace (tower b)] [OpensMeasurableSpace (tower b)]
    (μ : Measure (tower b)) [IsProbabilityMeasure μ]
    (inv : ∀ (g : (tower b)) (A : Set (tower b)), MeasurableSet A →
      μ ((fun x => g * x) ⁻¹' A) = μ A)
    (ι : Loop →* (tower b)) (mon : Loop →* Mon)
    (γ : J → Loop) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (zero : ∀ i (k : ℕ), 0 < k → mon (γ i) ^ k ≠ 1 →
      μ {x : (tower b) | ((x⁻¹ * (ι (γ i) ^ k * x) : tower b) : Δ) ∈ H₀} = 0)
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)] [∀ n i, DecidableEq (C n i)] (labels : ∀ n i, Finset (C n i))
    (tag : ∀ n i, I n → Option (C n i))
    (e deg : ∀ n i, C n i → ℕ) [∀ n i c, NeZero (e n i c)]
    (labelEq : ∀ n i, labels n i = discMarked (mon (γ i)) (eps i) (e n i))
    (basepoint : ℕ → J → ℂ) (nonzero : ∀ n i, basepoint n i ≠ 0)
    (fiberChart : ∀ n i, ((tower b) ⧸ (tower n).comap (tower b).subtype) ≃
      {p : (Σ x, Fin (deg n i x)) × ℂ // p.2 ^ e n i p.1.1 = basepoint n i})
    (rotate : ∀ n i a, (fiberChart n i ((MulAction.toPermHom (tower b) ((tower b) ⧸ (tower n).comap (tower b).subtype) (ι (γ i))) a)).val =
      ((fiberChart n i a).val.1, Complex.exp
        (2 * Real.pi * Complex.I / e n i (fiberChart n i a).val.1.1) *
        (fiberChart n i a).val.2))
    (outside : ∀ n i j, (¬∃ y : ↥(labels n i), tag n i j = some y.val) → IsUnit (x n i j))
    (err : ∀ n i, ↥(labels n i) → ℕ → Polynomial ℝ)
    (low : ∀ n i (y : ↥(labels n i)), ∀ j < e n i y.val,
      (err n i y j).degree < (r : WithBot ℕ))
    (positive : ∀ n i (y : ↥(labels n i)), 0 < e n i y.val)
    (parameter : ∀ n i (y : ↥(labels n i)),
      ∀ j : {j // tag n i j = some y.val}, Γ(Z n, U n j.val))
    (equation : ∀ n i (y : ↥(labels n i)) (j : {j // tag n i j = some y.val}),
      x n i j.val ∣ parameter n i y j ^ e n i y.val)
    (H : J → ℕ → Type) [∀ i k, AddCommGroup (H i k)] [∀ i k, Module ℂ (H i k)]
    [∀ i k, FiniteDimensional ℂ (H i k)]
    (base : ∀ i, ∀ᶠ k in atTop, (finrank ℂ (H i k) : ℝ) = (q i).eval ((Q*k : ℕ) : ℝ))
    (T : ∀ n i, ↥(labels n i) → ℕ → ℕ → Type)
    [∀ n i y j k, AddCommGroup (T n i y j k)] [∀ n i y j k, Module ℂ (T n i y j k)]
    [∀ n i y j k, FiniteDimensional ℂ (T n i y j k)]
    (principal : ∀ n i (y : ↥(labels n i)) j k,
      let coords := volumeMatchedCoordinate (B n k i).sections (tag n i) y.val
      let t := fun a : {a // tag n i a = some y.val} => volumeBranchParameter (x n i) (tag n i) y.val (parameter n i y) a.val
      LinearMap.ker (volumeImageTransition (volumePowerChartMap coords t j)
        (volumePowerChartMap coords t (j+1)) (volumePowerImageKer coords t j))
        →ₗ[ℂ] (Fin (deg n i y.val) → H i k))
    (support : ∀ n i y j k, LinearMap.ker (principal n i y j k) →ₗ[ℂ] T n i y j k)
    (L V : ∀ n i, ↥(labels n i) → ℕ → ℕ → Type)
    [∀ n i y j k, AddCommGroup (L n i y j k)] [∀ n i y j k, Module ℂ (L n i y j k)]
    [∀ n i y j k, AddCommGroup (V n i y j k)] [∀ n i y j k, Module ℂ (V n i y j k)]
    (bound : ∀ n i (y : ↥(labels n i)), ∀ j < e n i y.val, ∀ᶠ k in atTop,
      volumeTwistLift (L n i y j k) (V n i y j k) (principal n i y j k) (support n i y j k) ∧
      (finrank ℂ (T n i y j k) : ℝ) ≤ (err n i y j).eval ((Q*k : ℕ) : ℝ))
    {c : ℝ} (hc : 0 < c)
    {G : ℕ → Type} [∀ k, AddCommGroup (G k)] [∀ k, Module ℂ (G k)]
    {R : ℕ → ℕ → Type} [∀ n k, AddCommGroup (R n k)] [∀ n k, Module ℂ (R n k)]
    [∀ k, FiniteDimensional ℂ (G k)] [∀ n k, FiniteDimensional ℂ (R n k)]
    {K : Type} [Field K] [Algebra ℂ K] [∀ n, Module K (Z n).functionField] [∀ n, IsScalarTower ℂ K (Z n).functionField]
    (coeff : ∀ k, G (Q*k) →ₗ[ℂ] K) (hcoeff : ∀ k, Function.Injective (coeff k))

    (basis : ∀ n, Fin (Fintype.card ((tower b) ⧸ (tower n).comap (tower b).subtype)) → (Z n).functionField)
    (indep : ∀ n, LinearIndependent K (basis n))
    (cut : ∀ n k, G (Q*k) →ₗ[ℂ] R n k)
    (products : ∀ n, ∀ᶠ k in atTop, ∀ i (a : LinearMap.ker (cut n k)),
      ∃ v, generic n k v = coeff k a.val • basis n i)
    (cutPoly : ℕ → Polynomial ℝ) (cutDegree : ∀ n, (cutPoly n).natDegree ≤ r)
    (cutUpper : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (R n k) : ℝ) ≤
      (cutPoly n).eval ((Q*k : ℕ) : ℝ))
    (upperSpace : ℕ → Type) [∀ k, AddCommGroup (upperSpace k)]
    [∀ k, Module ℂ (upperSpace k)] [∀ k, FiniteDimensional ℂ (upperSpace k)]
    (embed : ∀ᶠ k in atTop, ∃ f : G (Q*k) →ₗ[ℂ] upperSpace k, Function.Injective f)
    (poly : Polynomial ℝ) (polyDegree : poly.natDegree ≤ r + 1)
    (hilbert : ∀ᶠ k in atTop, (finrank ℂ (upperSpace k) : ℝ) = poly.eval ((Q*k : ℕ) : ℝ))
    (big : ∀ N : ℕ, ∃ k ≥ N, c ≤ ((r+1).factorial : ℝ) / ((Q*k : ℕ) : ℝ)^(r+1) *
      finrank ℂ (G (Q*k)))
    {D : Type} (Y : ℕ → ∀ j, Resolution D j)
    [∀ n k, FiniteDimensional ℂ (Y n (Q*k)).regular]
    {W : ℕ → Type} [∀ n, Field (W n)] [∀ n, Algebra ℂ (W n)]
    (faithful : ∀ n k, Function.Injective (generic n k))
    [∀ n k j, IsNoetherianRing ((Y n (Q*k)).S j)]
    [∀ n k j, IsIntegrallyClosed ((Y n (Q*k)).S j)]
    (pull : ∀ n k, ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (Q*k) (x n))
      →ₗ[ℂ] (Y n (Q*k)).M)
    (incl : ∀ n, (Z n).functionField →+* W n)
    (read : ∀ n k, (Y n (Q*k)).M → W n)
    (unit : ∀ n, ℕ → (W n)ˣ)
    (compat : ∀ n k t, read n k (pull n k t) = (unit n k : W n) * incl n t.val)
    (hz : ∀ n k j, ((Y n (Q*k)).C j).z ((Y n (Q*k)).C j).a ≠ 0)
    (rays : ∀ n k j (P : Ideal ((Y n (Q*k)).S j)) [P.IsPrime], P.height ≤ 1 →
      Vol473RayChart (Z n) (U n) (hZ n) (w n k) (Q*k) (x n) (algebraMap ((Y n (Q*k)).S j) (Localization.AtPrime P)
        (((Y n (Q*k)).C j).z ((Y n (Q*k)).C j).a))
        (fun t => algebraMap ((Y n (Q*k)).S j) (Localization.AtPrime P)
          ((Y n (Q*k)).logChart j (pull n k t))))
    (ample : ℕ → ℕ → Type) [∀ n j, AddCommGroup (ample n j)]
    [∀ n j, Module ℂ (ample n j)] [∀ n j, FiniteDimensional ℂ (ample n j)]
    (modelEmbed : ∀ n, ∀ᶠ j in atTop, ∃ f : (Y n j).regular →ₗ[ℂ] ample n j,
      Function.Injective f)
    (modelPoly : ℕ → Polynomial ℝ) (modelDegree : ∀ n, (modelPoly n).natDegree ≤ r+1)
    (modelHilbert : ∀ n, ∀ᶠ j in atTop,
      (finrank ℂ (ample n j) : ℝ) = (modelPoly n).eval (j : ℝ))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    0 < volumeMultiplePeak r Q (fun j => finrank ℂ (G j)) ∧
    ∀ᶠ n in atTop, volumeMultiplePeak r Q (fun j => finrank ℂ (G j)) / (2 * ((tower b).index : ℝ)) ≤
      sInf {t : ℝ | ∀ᶠ j : ℕ in atTop, ((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
        finrank ℂ (Y (φ n) j).regular ≤ t} / ((tower (φ n)).index : ℝ) := by
  classical
  have inter := volume_closed_hu tower H₀ U₀ compactH downU closedU sepU memHU
  have vanish : ∀ i (k : ℕ), 0 < k → mon (γ i) ^ k ≠ 1 →
      μ {x : tower b | x⁻¹ * (ι (γ i) ^ k * x) ∈
        (⨅ n, (tower n).comap (tower b).subtype)} = 0 := by
    intro i k hk hne
    rw [volume_stage_hu tower H₀ b inter (ι (γ i) ^ k)]
    exact zero i k hk hne
  have anti : Antitone (fun n => (tower n).comap (tower b).subtype) :=
    fun _ _ h _ hx => down h hx
  obtain ⟨ha, lower⟩ := volume_envelope_disc Q hQ Z U hZ w x chart generic matching hx B r q bd
    intersection lead (Sheets := fun n => (tower b) ⧸ (tower n).comap (tower b).subtype)
    (fun i => mon (γ i)) eps pos (fun n i => MulAction.toPermHom (tower b) ((tower b) ⧸ (tower n).comap (tower b).subtype) (ι (γ i)))
    (fun i k hk => volume_group_coset_decay (fun n => (tower n).comap (tower b).subtype) anti ho μ inv (ι (γ i)) k
      (by
        have hz' := vanish i k (Nat.pos_of_ne_zero (fun h => hk (by rw [h, pow_zero]))) hk
        refine Eq.trans (congrArg μ ?_) hz'
        ext x
        change ((ι (γ i) ^ k * x : (tower b)) : (tower b) ⧸ (⨅ n, (tower n).comap (tower b).subtype)) =
          (x : (tower b) ⧸ (⨅ n, (tower n).comap (tower b).subtype)) ↔ _
        exact eq_comm.trans QuotientGroup.eq)) labels tag e deg
    labelEq (fun n i => volume_kummer_rotated_atlas (MulAction.toPermHom (tower b) ((tower b) ⧸ (tower n).comap (tower b).subtype) (ι (γ i)))
      (e n i) (deg n i) (basepoint n i) (nonzero n i) (fiberChart n i) (rotate n i))
    outside err low positive parameter equation H base T principal support L V bound
    hc (G := G) (R := R) (K := K) coeff hcoeff basis indep cut products cutPoly cutDegree cutUpper
    upperSpace embed poly polyDegree hilbert big Y faithful pull incl read unit compat hz rays ample modelEmbed modelPoly modelDegree modelHilbert φ hφ
  refine ⟨ha, ?_⟩
  refine volume_model_absolute_half tower down b (idx b) (fun n => sInf {t : ℝ | ∀ᶠ j : ℕ in atTop, ((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
        finrank ℂ (Y n j).regular ≤ t})
    (volumeMultiplePeak r Q (fun j => finrank ℂ (G j))) φ hφ ?_
  filter_upwards [lower] with k hk
  have hcard : ((tower (φ k)).comap (tower b).subtype).index =
      Fintype.card ((tower b) ⧸ (tower (φ k)).comap (tower b).subtype) := by
    change Nat.card ((tower b) ⧸ (tower (φ k)).comap (tower b).subtype) = _
    exact Nat.card_eq_fintype_card
  rw [hcard]
  exact hk
#print axioms volume_hu_envelope
end Q473Plus.Cad
