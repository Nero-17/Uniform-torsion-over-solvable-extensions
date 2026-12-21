import Q473VolumeNormalNoCofinalCap
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
theorem volume_strict_bad_subsequence (P : ℕ → Prop)
    (bad : ∃ᶠ n in atTop, P n) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, P (φ n) := by
  classical
  have chooseNext : ∀ k : ℕ, ∃ n : ℕ, k < n ∧ P n := by
    intro k
    by_contra h
    exact bad ((eventually_gt_atTop k).mono fun n hn hp => h ⟨n, hn, hp⟩)
  choose nextTerm greater holds using chooseNext
  let φ : ℕ → ℕ := Nat.rec (nextTerm 0) (fun _ m => nextTerm m)
  refine ⟨φ, strictMono_nat_of_lt_succ (fun n => greater (φ n)), ?_⟩
  intro n
  cases n with
  | zero => exact holds 0
  | succ n => exact holds (φ n)

open Fin.CommRing in
theorem volume_normal_uniform_models {J : Type} [Fintype J]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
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
    (hx : ∀ n i j, x n i j ≠ 0)
    [∀ n i j, IsNoetherianRing (Fibre (x n i) j)]
    (B : ∀ n k i, BoundaryAtlas (vol473Chart (Z n) (U n) (w n k) (hZ n)) (x n i) (m k))
    [∀ n k i, FiniteDimensional ℂ (B n k i).sections]
    (r : ℕ)
    (F : J → ℕ → ℕ → Type) [∀ i a k, AddCommGroup (F i a k)]
    [∀ i a k, Module ℂ (F i a k)] [∀ i a k, FiniteDimensional ℂ (F i a k)]
    (seq : ∀ i a, a < r → ∀ᶠ k in atTop,
      ∃ (mul : F i a k →ₗ[ℂ] F i a (k+1)) (res : F i a (k+1) →ₗ[ℂ] F i (a+1) (k+1)),
        Function.Injective mul ∧ LinearMap.range mul = LinearMap.ker res ∧
          Function.Surjective res)
    (p : J → ℕ → Polynomial ℝ)
    (hp : ∀ i a, a ≤ r → ∀ᶠ k in atTop, (finrank ℂ (F i a k) : ℝ) = (p i a).eval (k : ℝ))
    (bd : ∀ i a, a ≤ r → (p i a).natDegree ≤ r - a)
    (intersection : J → ℝ)
    (last : ∀ i, ∀ᶠ k in atTop, (finrank ℂ (F i r k) : ℝ) = intersection i)
    {Δ Mon : Type} [Group Δ] [Group Mon]
    (tower : ℕ → Subgroup Δ) (down : Antitone tower)
    (idx : ∀ n, 0 < (tower n).index) (b : ℕ)
    [∀ n, (tower n).Normal]
    [∀ n, Fintype ((tower b) ⧸ (tower n).comap (tower b).subtype)]
    (mon : (tower b) →* Mon)
    (kernel : ∀ g : tower b, (∀ n, g.val ∈ tower n) → mon g = 1)
    (γ : J → tower b) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)] [∀ n i, DecidableEq (C n i)] (labels : ∀ n i, Finset (C n i))
    (tag : ∀ n i, I n → Option (C n i))
    (e deg : ∀ n i, C n i → ℕ) [∀ n i c, NeZero (e n i c)]
    (labelEq : ∀ n i, labels n i = discMarked (mon (γ i)) (eps i) (e n i))
    (basepoint : ℕ → J → ℂ) (nonzero : ∀ n i, basepoint n i ≠ 0)
    (fiberChart : ∀ n i, ((tower b) ⧸ (tower n).comap (tower b).subtype) ≃
      {p : (Σ x, Fin (deg n i x)) × ℂ // p.2 ^ e n i p.1.1 = basepoint n i})
    (rotate : ∀ n i a, (fiberChart n i ((MulAction.toPermHom (tower b) ((tower b) ⧸ (tower n).comap (tower b).subtype) (γ i)) a)).val =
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
    (T : ∀ n i, ↥(labels n i) → ℕ → ℕ → Type)
    [∀ n i y j k, AddCommGroup (T n i y j k)] [∀ n i y j k, Module ℂ (T n i y j k)]
    [∀ n i y j k, FiniteDimensional ℂ (T n i y j k)]
    (principal : ∀ n i (y : ↥(labels n i)) j k,
      let coords := volumeMatchedCoordinate (B n k i).sections (tag n i) y.val
      let t := fun a : {a // tag n i a = some y.val} => volumeBranchParameter (x n i) (tag n i) y.val (parameter n i y) a.val
      LinearMap.ker (volumeImageTransition (volumePowerChartMap coords t j)
        (volumePowerChartMap coords t (j+1)) (volumePowerImageKer coords t j))
        →ₗ[ℂ] (Fin (deg n i y.val) → F i 0 (m k)))
    (support : ∀ n i y j k, LinearMap.ker (principal n i y j k) →ₗ[ℂ] T n i y j k)
    (L V : ∀ n i, ↥(labels n i) → ℕ → ℕ → Type)
    [∀ n i y j k, AddCommGroup (L n i y j k)] [∀ n i y j k, Module ℂ (L n i y j k)]
    [∀ n i y j k, AddCommGroup (V n i y j k)] [∀ n i y j k, Module ℂ (V n i y j k)]
    (bound : ∀ n i (y : ↥(labels n i)), ∀ j < e n i y.val, ∀ᶠ k in atTop,
      volumeTwistLift (L n i y j k) (V n i y j k) (principal n i y j k) (support n i y j k) ∧
      (finrank ℂ (T n i y j k) : ℝ) ≤ (err n i y j).eval (m k : ℝ))
    {c : ℝ} (hc : 0 < c)
    {G : ℕ → Type} [∀ k, AddCommGroup (G k)] [∀ k, Module ℂ (G k)]
    {R : ℕ → ℕ → Type} [∀ n k, AddCommGroup (R n k)] [∀ n k, Module ℂ (R n k)]
    [∀ k, FiniteDimensional ℂ (G k)] [∀ n k, FiniteDimensional ℂ (R n k)]
    {K : Type} [Field K] [Algebra ℂ K] [∀ n, Algebra K (Z n).functionField] [∀ n, IsScalarTower ℂ K (Z n).functionField]
    (coeff : ∀ k, G k →ₗ[ℂ] K) (hcoeff : ∀ k, Function.Injective (coeff k))

    [∀ n, FiniteDimensional K (Z n).functionField]
    (degree : ∀ n, finrank K (Z n).functionField = Fintype.card ((tower b) ⧸ (tower n).comap (tower b).subtype))
    (cut : ∀ n k, G k →ₗ[ℂ] R n k)
    (pole : ∀ n, I n → (Z n).functionField)
    (nz : ∀ n j, pole n j ≠ 0)
    (regular : ∀ n i j, pole n j * ((Module.finBasis K (Z n).functionField).reindex (finCongr (degree n))) i ∈ sectionRegularRing (Z n) (U n j) (hZ n j))
    (vanish : ∀ n k (a : LinearMap.ker (cut n k)) j,
      ((↑(w n k j) : (Z n).functionField)⁻¹ *
       algebraMap K (Z n).functionField (coeff k a.val)) / pole n j ∈
       sectionRegularRing (Z n) (U n j) (hZ n j))
    (cutPoly : ℕ → Polynomial ℝ) (cutDegree : ∀ n, (cutPoly n).natDegree ≤ r)
    {S : ℕ → ℕ → Type} [∀ n k, AddCommGroup (S n k)] [∀ n k, Module ℂ (S n k)]
    [∀ n k, FiniteDimensional ℂ (S n k)]
    (errorEmbed : ∀ n, ∀ᶠ k in atTop, ∃ f : R n k →ₗ[ℂ] S n k, Function.Injective f)
    (errorHilbert : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (S n k) : ℝ) =
      (cutPoly n).eval (m k : ℝ))
    (upperSpace : ℕ → Type) [∀ k, AddCommGroup (upperSpace k)]
    [∀ k, Module ℂ (upperSpace k)] [∀ k, FiniteDimensional ℂ (upperSpace k)]
    (embed : ∀ᶠ k in atTop, ∃ f : G k →ₗ[ℂ] upperSpace k, Function.Injective f)
    (poly : Polynomial ℝ) (polyDegree : poly.natDegree ≤ r + 1)
    (hilbert : ∀ᶠ k in atTop, (finrank ℂ (upperSpace k) : ℝ) = poly.eval (m k : ℝ))
    (big : ∀ N : ℕ, ∃ k ≥ N, c ≤ ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (G k))
    {D : Type} (Y : ℕ → ∀ j, Resolution D j)
    [∀ n k, FiniteDimensional ℂ (Y n (m k)).regular]
    {W : ℕ → Type} [∀ n, Field (W n)] [∀ n, Algebra ℂ (W n)]
    [∀ n k j, IsNoetherianRing ((Y n (m k)).S j)]
    [∀ n k j, IsIntegrallyClosed ((Y n (m k)).S j)]
    (pull : ∀ n k, ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (m k) (x n))
      →ₗ[ℂ] (Y n (m k)).M)
    (incl : ∀ n, (Z n).functionField →+* W n)
    (read : ∀ n k, (Y n (m k)).M → W n)
    (unit : ∀ n, ℕ → (W n)ˣ)
    (compat : ∀ n k t, read n k (pull n k t) = (unit n k : W n) * incl n t.val)
    (hz : ∀ n k j, ((Y n (m k)).C j).z ((Y n (m k)).C j).a ≠ 0)
    (rays : ∀ n k j (P : Ideal ((Y n (m k)).S j)) [P.IsPrime], P.height ≤ 1 →
      Vol473RayChart (Z n) (U n) (hZ n) (w n k) (m k) (x n) (algebraMap ((Y n (m k)).S j) (Localization.AtPrime P)
        (((Y n (m k)).C j).z ((Y n (m k)).C j).a))
        (fun t => algebraMap ((Y n (m k)).S j) (Localization.AtPrime P)
          ((Y n (m k)).logChart j (pull n k t)))) :
    ∃ a : ℝ, 0 < a ∧ 0 < a / (2 * ((tower b).index : ℝ)) ∧
      ∃ M : ℕ, ∀ n ≥ M,
        ENNReal.ofReal (a / (2 * ((tower b).index : ℝ))) * ((tower n).index : ENNReal) <
        limsup (fun j : ℕ => ENNReal.ofReal (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
          finrank ℂ (Y n j).regular)) atTop := by
  classical
  obtain ⟨a, ha, lower⟩ := volume_normal_no_cofinal_cap hm Z U hZ w x hx B r
    F seq p hp bd intersection last tower down idx b mon kernel γ eps pos labels tag e deg labelEq
    basepoint nonzero fiberChart rotate outside err low positive parameter equation
    T principal support L V bound hc (G := G) (R := R) (K := K) coeff hcoeff degree
    cut pole nz regular vanish cutPoly cutDegree (S := S) errorEmbed errorHilbert
    upperSpace embed poly polyDegree hilbert big Y pull incl read unit compat hz rays
  refine ⟨a, ha, (lower id tendsto_id).1, ?_⟩
  apply eventually_atTop.mp
  by_contra bad
  have freq : ∃ᶠ n in atTop,
      limsup (fun j : ℕ => ENNReal.ofReal (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
        finrank ℂ (Y n j).regular)) atTop ≤
      ENNReal.ofReal (a / (2 * ((tower b).index : ℝ))) * ((tower n).index : ENNReal) := by
    intro h
    exact bad (h.mono fun _ hn => lt_of_not_ge hn)
  obtain ⟨φ, hφ, cap⟩ := volume_strict_bad_subsequence _ freq
  exact (lower φ hφ.tendsto_atTop).2 (Eventually.of_forall cap)
#print axioms volume_strict_bad_subsequence
#print axioms volume_normal_uniform_models
end Q473Plus.Cad
