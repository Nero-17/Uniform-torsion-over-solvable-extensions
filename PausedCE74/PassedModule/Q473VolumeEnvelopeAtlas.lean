import Q473VolumeEnvelopeModel
import Vol473OrderJoin
import Q473VolumeRestrict
import Q473VolumeSharpTaggedAtlasRetained
import Q473VolumeCycleCenterDisc
import Q473Plus.Volume.AtlasCost
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 7600000
theorem volume_envelope_atlas {J : Type} [Fintype J]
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
    {S : ℕ → J → Type} [∀ n i, Fintype (S n i)]
    (marked : ∀ n i, S n i → Prop) [∀ n i, DecidablePred (marked n i)]
    (d : ℕ → ℕ)
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)] [∀ n i, DecidableEq (C n i)] (labels : ∀ n i, Finset (C n i))
    (tag : ∀ n i, I n → Option (C n i))
    (e deg : ∀ n i, C n i → ℕ)
    {P : ∀ n i, C n i → Type} [∀ n i c, Fintype (P n i c)]
    (center : ∀ n i, S n i → Σ c, P n i c)
    (disc : ∀ n i c (p : P n i c), Fin (e n i c) ≃ {s // center n i s = ⟨c,p⟩})
    (count : ∀ n i c, Fintype.card (P n i c) = deg n i c)
    (same : ∀ n i s, marked n i s ↔ (center n i s).1 ∈ labels n i)
    (outside : ∀ n i k (a : (B n k i).sections) j,
      (¬∃ y : ↥(labels n i), tag n i j = some y.val) → a.val j = 0)
    (err : ∀ n i, ↥(labels n i) → ℕ → Polynomial ℝ)
    (branch : ∀ n i (y : ↥(labels n i)),
      (∑ j ∈ Finset.range (e n i y.val), err n i y j).degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop,
        (finrank ℂ (LinearMap.range (volumeBranchRestriction (B n k i).sections
          (tag n i) y.val)) : ℝ) ≤
          (e n i y.val : ℝ) * deg n i y.val * (q i).eval ((Q*k : ℕ) : ℝ) +
            (∑ j ∈ Finset.range (e n i y.val), err n i y j).eval ((Q*k : ℕ) : ℝ))
    {c : ℝ} (hc : 0 < c)
    {G : ℕ → Type} [∀ k, AddCommGroup (G k)] [∀ k, Module ℂ (G k)]
    {R : ℕ → ℕ → Type} [∀ n k, AddCommGroup (R n k)] [∀ n k, Module ℂ (R n k)]
    [∀ k, FiniteDimensional ℂ (G k)] [∀ n k, FiniteDimensional ℂ (R n k)]
    {K : Type} [Field K] [Algebra ℂ K] [∀ n, Module K (Z n).functionField] [∀ n, IsScalarTower ℂ K (Z n).functionField]
    (coeff : ∀ k, G (Q*k) →ₗ[ℂ] K) (hcoeff : ∀ k, Function.Injective (coeff k))

    (basis : ∀ n, Fin (d n) → (Z n).functionField)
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
    (orders : ∀ n k j (P : Ideal ((Y n (Q*k)).S j)) [P.IsPrime], P.height ≤ 1 →
      vol473LocalOrder (algebraMap ((Y n (Q*k)).S j) (Localization.AtPrime P)
        (((Y n (Q*k)).C j).z ((Y n (Q*k)).C j).a))
        (fun t => algebraMap ((Y n (Q*k)).S j) (Localization.AtPrime P)
          ((Y n (Q*k)).logChart j (pull n k t))) (Q*k))
    (ample : ℕ → ℕ → Type) [∀ n j, AddCommGroup (ample n j)]
    [∀ n j, Module ℂ (ample n j)] [∀ n j, FiniteDimensional ℂ (ample n j)]
    (modelEmbed : ∀ n, ∀ᶠ j in atTop, ∃ f : (Y n j).regular →ₗ[ℂ] ample n j,
      Function.Injective f)
    (modelPoly : ℕ → Polynomial ℝ) (modelDegree : ∀ n, (modelPoly n).natDegree ≤ r+1)
    (modelHilbert : ∀ n, ∀ᶠ j in atTop,
      (finrank ℂ (ample n j) : ℝ) = (modelPoly n).eval (j : ℝ)) :
    0 < volumeMultiplePeak r Q (fun j => finrank ℂ (G j)) ∧
    ∀ n, (d n : ℝ) * volumeMultiplePeak r Q (fun j => finrank ℂ (G j)) - ((r+1 : ℕ) : ℝ) *
      (∑ i, intersection i * ((Finset.univ.filter (marked n i)).card : ℝ)) ≤
        sInf {x : ℝ | ∀ᶠ j : ℕ in atTop, ((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
        finrank ℂ (Y n j).regular ≤ x} := by
  classical
  let res := fun n k => LinearMap.pi fun i : J => LinearMap.pi fun j : I n =>
      ((Ideal.span ({x n i j ^ (Q*k)} : Set Γ(Z n, U n j))).restrictScalars ℂ).mkQ.comp (chart n k j)
  choose extension he using fun n k => vol473_extension_of_orders (Y n (Q*k))
    (Z n) (U n) (hZ n) (w n k) (x n) (pull n k) (incl n) (read n k)
    (unit n k) (compat n k) (hz n k) (orders n k)
  have dim (n k : ℕ) : finrank ℂ (LinearMap.ker (res n k)) ≤
      finrank ℂ (Y n (Q*k)).regular := by
    let M := markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (Q*k) (x n)
    let g : LinearMap.ker (res n k) →ₗ[ℂ] M :=
      ((generic n k).comp (LinearMap.ker (res n k)).subtype).codRestrict M (by
        intro y
        have hker : LinearMap.ker (res n k) ≤ LinearMap.ker (M.mkQ.comp (generic n k)) :=
          (volume_restriction_same_kernel (Z n) (U n) (hZ n) (w n k) (Q*k)
            (x n) (generic n k) (chart n k) (matching n k)).ge
        have hy : y.val ∈ LinearMap.ker (M.mkQ.comp (generic n k)) := hker y.property
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero] at hy
        exact hy)
    have hi : Function.Injective ((extension n k).comp g) := by
      intro y z h
      exact Subtype.ext (faithful n k (congrArg Subtype.val (he n k h)))
    exact LinearMap.finrank_le_finrank_of_injective hi
  have centers : ∀ n i, ↥(Finset.univ.filter (marked n i)) ≃
      (Σ y : ↥(labels n i), Fin (e n i y.val) × Fin (deg n i y.val)) := by
    intro n i
    apply Fintype.equivOfCardEq
    rw [Fintype.card_coe, Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin]
    let E : (Σ q : Σ c, P n i c, Fin (e n i q.1)) ≃ S n i :=
      (Equiv.sigmaCongrRight (fun q : Σ c, P n i c => disc n i q.1 q.2)).trans
        (Equiv.sigmaFiberEquiv (center n i))
    exact volume_cycle_center_attached (e := e n i) (center n i) E
      (fun q j => (disc n i q.1 q.2 j).property) (labels n i) (marked n i)
      (same n i) (deg n i) (count n i)
  refine volume_envelope_model Q hQ r q intersection lead marked d res bd
    (fun n k i => finrank ℂ (B n k i).sections) ?_ ?_ Z generic faithful hc (G := G) (R := R) (K := K) coeff hcoeff basis indep cut products
    cutPoly cutDegree cutUpper upperSpace embed poly polyDegree hilbert big
    Y dim ample modelEmbed modelPoly modelDegree modelHilbert
  · intro n k
    rw [← Finset.mul_sum]
    exact marked_local_image_cost (Z n) (U n) (hZ n) (w n k) (Q*k) (x n) (chart n k)
      (generic n k) (matching n k) (hx n) (B n k)
  intro n i
  have count : (Finset.univ.filter (marked n i)).card =
      ∑ y ∈ labels n i, e n i y * deg n i y := by
    have h := Fintype.card_congr (centers n i)
    rw [Fintype.card_coe, Fintype.card_sigma] at h
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    exact h.trans (Finset.sum_attach (labels n i) (fun y => e n i y * deg n i y))
  rw [count]
  exact volume_tagged_ray_upper (fun k => (B n k i).sections) (tag n i) (labels n i)
    (e n i) (deg n i) r (q i) (fun k => Q*k) (outside n i) (err n i) (branch n i)

#print axioms volume_envelope_atlas
end Q473Plus.Cad
