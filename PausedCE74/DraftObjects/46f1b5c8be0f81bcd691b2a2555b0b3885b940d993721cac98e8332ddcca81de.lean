import Q473VolumeSNCPositiveTests
import Q473VolumeSNCPointPower
open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

open scoped Classical
open Fin.CommRing in
theorem volume_snc_positive_branch_mass {ι J : Type} [Fintype J]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {G P : Type} [Group G] [Group P] (monodromy : G →* P)
    (action : ∀ n, G →* Equiv.Perm (D n))
    {L : J → Type} [∀ i, CommGroup (L i)]
    (localLoop : ∀ i, L i →* G) (N : J → ℕ)
    (meridian : ∀ i, Fin (N i) → L i) (weight : ∀ i, Fin (N i) → ℕ)
    (loop : J → G)
    (snc : ∀ i, loop i = localLoop i (∏ j, meridian i j ^ (weight i j + 1)))
    (tested : ∀ i (v : Fin (N i) → ℕ), (∀ j, 0 < v j) →
      monodromy (localLoop i (∏ j, meridian i j ^ v j)) ≠ 1 →
      Tendsto (fun n => ((fixedSheets
        (action n (localLoop i (∏ j, meridian i j ^ v j))) 1).card : ℝ) /
        Fintype.card (D n)) atTop (𝓝 0))
    (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (O : ∀ n i, C n i → Type) [∀ n i c, Fintype (O n i c)]
    (count : ∀ n i c, Fintype.card (O n i c) = deg n i c)
    (cycles : ∀ n i, (Σ c, O n i c × Fin (e n i c)) ≃ D n)
    (advance : ∀ n i c a j, action n (loop i) (cycles n i ⟨c,a,j⟩) = cycles n i ⟨c,a,j+1⟩)
 :
    (∀ n i, (Finset.univ.filter (fun d : D n =>
      ((cycles n i).symm d).1 ∈ discMarked (monodromy (loop i)) (eps i) (e n i))).card =
      ∑ c ∈ discMarked (monodromy (loop i)) (eps i) (e n i), e n i c * deg n i c) ∧
    (∀ i, Tendsto (fun n =>
      ((∑ c ∈ discMarked (monodromy (loop i)) (eps i) (e n i), e n i c * deg n i c : ℕ) : ℝ) /
        Fintype.card (D n)) atTop (𝓝 0)) ∧
    (∀ n i, Fintype.card (D n) = ∑ c, e n i c * deg n i c) := by
  have null : ∀ i k, monodromy (loop i) ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (action n (loop i)) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0) := by
    intro i k hk
    let g := localLoop i (∏ j, meridian i j ^ ((weight i j + 1) * k))
    have eq : g = loop i ^ k := by
      rw [snc i, ← map_pow, ← Finset.prod_pow]
      simp only [g, pow_mul]
    have nontrivial : monodromy g ≠ 1 := by rwa [eq, map_pow]
    have hkpos : 0 < k := Nat.pos_of_ne_zero (by
      intro hk0
      exact hk (by rw [hk0, pow_zero]))
    have lim : Tendsto (fun n => ((fixedSheets (action n g) 1).card : ℝ) /
        Fintype.card (D n)) atTop (𝓝 0) :=
      tested i (fun j => (weight i j + 1) * k)
        (fun j => Nat.mul_pos (Nat.succ_pos _) hkpos) nontrivial
    rw [eq] at lim
    simpa only [map_pow, fixedSheets, pow_one] using lim
  exact volume_grouped_cycle_mass (C := C) (fun i => monodromy (loop i)) eps pos
    (fun n i => action n (loop i)) null e deg O count cycles advance

open Fin.CommRing in
theorem volume_snc_positive_grouped_zero_peak {ι J : Type} [Fintype J]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {G P : Type} [Group G] [Group P] (monodromy : G →* P)
    (action : ∀ n, G →* Equiv.Perm (D n))
    {L : J → Type} [∀ i, CommGroup (L i)]
    (localLoop : ∀ i, L i →* G) (N : J → ℕ)
    (meridian : ∀ i, Fin (N i) → L i) (weight : ∀ i, Fin (N i) → ℕ)
    (loop : J → G)
    (snc : ∀ i, loop i = localLoop i (∏ j, meridian i j ^ (weight i j + 1)))
    (tested : ∀ i (v : Fin (N i) → ℕ), (∀ j, 0 < v j) →
      monodromy (localLoop i (∏ j, meridian i j ^ v j)) ≠ 1 →
      Tendsto (fun n => ((fixedSheets
        (action n (localLoop i (∏ j, meridian i j ^ v j))) 1).card : ℝ) /
        Fintype.card (D n)) atTop (𝓝 0))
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
  let reindex := fun n i c =>
    (Equiv.prodComm (Fin (e n i c)) (Fin (deg n i c))).trans
      (Equiv.prodCongr (Fintype.equivFinOfCardEq (count n i c)).symm
        (Equiv.refl (Fin (e n i c))))
  let E : ∀ n i, (Σ c, Fin (e n i c) × Fin (deg n i c)) ≃ D n :=
    fun n i => (Equiv.sigmaCongrRight (reindex n i)).trans (cycles n i)
  have step : ∀ n i c j k, action n (loop i) (E n i ⟨c,j,k⟩) = E n i ⟨c,j+1,k⟩ := by
    intro n i c j k
    exact advance n i c ((Fintype.equivFinOfCardEq (count n i c)).symm k) j
  have grouped := volume_snc_positive_branch_mass (C := C) monodromy action localLoop N
    meridian weight loop snc tested eps pos e deg O count cycles advance
  refine volume_snc_positive_tests_peak (C := C) monodromy action localLoop N
    meridian weight loop snc tested eps pos e deg E step hm charts upper Z U hZ w x chart
    generic matching hg pull incl read unit compat hz rays hx B b ind base inj t lift
    clear emb q qdeg hilb T embed hp hd ht positive boundary bd
    (fun n i => (Finset.univ.filter (fun y : D n => ((cycles n i).symm y).1 ∈
      discMarked (monodromy (loop i)) (eps i) (e n i))).card)
    grouped.1 (fun _ _ => 0) ?_ ?_
  · intro n i
    simp [hr]
  · intro n i
    simpa only [Polynomial.eval_zero, add_zero] using length n i

open Fin.CommRing in
theorem volume_snc_positive_point_power_peak {ι J : Type} [Fintype J]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {G P : Type} [Group G] [Group P] (monodromy : G →* P)
    (action : ∀ n, G →* Equiv.Perm (D n))
    {L : J → Type} [∀ i, CommGroup (L i)]
    (localLoop : ∀ i, L i →* G) (N : J → ℕ)
    (meridian : ∀ i, Fin (N i) → L i) (weight : ∀ i, Fin (N i) → ℕ)
    (loop : J → G)
    (snc : ∀ i, loop i = localLoop i (∏ j, meridian i j ^ (weight i j + 1)))
    (tested : ∀ i (v : Fin (N i) → ℕ), (∀ j, 0 < v j) →
      monodromy (localLoop i (∏ j, meridian i j ^ v j)) ≠ 1 →
      Tendsto (fun n => ((fixedSheets
        (action n (localLoop i (∏ j, meridian i j ^ v j))) 1).card : ℝ) /
        Fintype.card (D n)) atTop (𝓝 0))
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
    (point : ∀ i, boundary i = 1)
    (RingAt : ∀ n i, C n i → Type)
    [∀ n i u, CommRing (RingAt n i u)] [∀ n i u, IsDomain (RingAt n i u)]
    [∀ n i u, Algebra ℂ (RingAt n i u)]
    (z : ∀ n i u, RingAt n i u) (hz' : ∀ n i u, z n i u ≠ 0)
    [∀ n i u, ∀ j : ℕ, FiniteDimensional ℂ
      (RingAt n i u ⧸ (Ideal.span {z n i u} : Ideal (RingAt n i u)) ^ j)]
    (FieldAt : ∀ n i, C n i → Type)
    [∀ n i u, Field (FieldAt n i u)] [∀ n i u, Algebra ℂ (FieldAt n i u)]
    [∀ n i u, FiniteDimensional ℂ (FieldAt n i u)]
    (residue : ∀ n i u, (RingAt n i u ⧸
      (Ideal.span {z n i u} : Ideal (RingAt n i u))) ≃ₗ[ℂ] FieldAt n i u)
    (degree : ∀ n i u, finrank ℂ (FieldAt n i u) = deg n i u)
    (split : ∀ n i, ∀ᶠ k in atTop, Nonempty ((B n k i).sections ≃ₗ[ℂ]
      (∀ u : ↥(discMarked (monodromy (loop i)) (eps i) (e n i)),
        RingAt n i u.val ⧸ (Ideal.span {z n i u.val} : Ideal (RingAt n i u.val)) ^
          (e n i u.val)))) :
    0 < liminf (fun n => ENNReal.ofReal
      (sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t} /
        (Fintype.card (D n) : ℝ))) atTop := by
  have grouped := volume_snc_positive_branch_mass (C := C) monodromy action localLoop N
    meridian weight loop snc tested eps pos e deg O count cycles advance
  refine volume_snc_positive_grouped_zero_peak (C := C) monodromy action localLoop N
    meridian weight loop snc tested eps pos e deg O count cycles advance hr hm charts upper
    Z U hZ w x chart generic matching hg pull incl read unit compat hz rays hx B
    b ind base inj t lift clear emb q qdeg hilb T embed hp hd ht positive boundary bd ?_
  intro n i
  filter_upwards [split n i] with k hk
  rw [point, Polynomial.eval_one, mul_one, grouped.1 n i, hk.some.finrank_eq,
    Module.finrank_pi_fintype]
  apply congrArg (fun v : ℕ => (v : ℝ))
  let marked := discMarked (monodromy (loop i)) (eps i) (e n i)
  calc
    _ = ∑ u : ↥marked, e n i u.val * deg n i u.val := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have calcLength := (volume_point_power_filtration ℂ (z n i u.val)
        (hz' n i u.val) (FieldAt n i u.val) (residue n i u.val) (e n i u.val)
        (Polynomial.C (finrank ℂ (RingAt n i u.val ⧸
          (Ideal.span {z n i u.val} : Ideal (RingAt n i u.val)) ^ (e n i u.val)) : ℝ))
        (by simp) 0 (by simp)).1
      exact calcLength.trans (congrArg (fun v => e n i u.val * v) (degree n i u.val))
    _ = _ := Finset.sum_attach marked (fun u => e n i u * deg n i u)

end Q473Plus.Cad
