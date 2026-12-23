import Mathlib

namespace Q473.CE74.Rows2309
open Module

theorem descent {L Ω I J : Type*} [Field L] [Field Ω] [Algebra L Ω]
    [Fintype J] (row : I → J → L) (x : J → Ω) (hx : x ≠ 0)
    (eq : ∀ i, ∑ j, row i j • x j = 0) :
    (∃ b : Set (J → L), b ⊆ Set.range row ∧ b.Finite ∧
      Submodule.span L b = Submodule.span L (Set.range row) ∧
      LinearIndependent L (fun v : b => v.val)) ∧
    ∃ y : J → L, y ≠ 0 ∧ ∀ i, ∑ j, row i j * y j = 0 := by
  classical
  constructor
  · obtain ⟨b, sub, sp, li⟩ := exists_linearIndependent L (Set.range row)
    exact ⟨b, sub, Set.finite_coe_iff.mp li.finite, by exact sp, li⟩
  · let B := Module.Free.chooseBasis L Ω
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨k, hk⟩ : ∃ k, B.repr (x j) k ≠ 0 := by
      by_contra! h
      apply hj
      apply B.repr.injective
      rw [map_zero]
      exact Finsupp.ext h
    let f := B.coord k
    refine ⟨fun a => f (x a), ?_, ?_⟩
    · intro h
      exact hk (congrFun h j)
    · intro i
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg f (eq i)

end Q473.CE74.Rows2309

namespace Q473Plus.Exact.Pair2316B

variable {R S O I J : Type*} [CommRing R] [CommRing S]
  [AddCommGroup O] [Module R O] [Fintype I] [Fintype J]

/-- The integral basis, applied separately to each entry, with the
basis index on the outside. -/
noncomputable def blocks (b : Module.Basis J R O) :
    (I → O) ≃ₗ[R] (J → I → R) where
  toFun x j i := b.equivFun (x i) j
  invFun y i := b.equivFun.symm (fun j => y j i)
  left_inv x := by
    funext i
    exact b.equivFun.symm_apply_apply (x i)
  right_inv y := by
    funext j i
    exact congrFun (b.equivFun.apply_symm_apply (fun k => y k i)) j
  map_add' x y := by
    funext j i
    simp
  map_smul' a x := by
    funext j i
    simp

/-- Scalar extension of the integral matrix action. -/
def extended (A : Matrix I I R) (x : I → O) (i : I) : O :=
  ∑ k, A i k • x k

variable (q : R →+* S) (b : Module.Basis J R O)

/-- Use the residue homomorphism modulo ℓ^n for q. -/
noncomputable def reduce (x : I → O) (j : J) (i : I) : S :=
  q (blocks b x j i)

def residue (A : Matrix I I R) : Matrix I I S :=
  Matrix.of fun i k => q (A i k)

def diagonal (A : Matrix I I S) (x : J → I → S) (j : J) : I → S :=
  A.mulVec (x j)

theorem reduce_extended (A : Matrix I I R) (x : I → O) :
    reduce q b (extended A x) = diagonal (residue q A) (reduce q b x) := by
  funext j i
  change q (b.equivFun (∑ k, A i k • x k) j) =
    ∑ k, q (A i k) * q (b.equivFun (x k) j)
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]

/-- Equality of the reduced images transfers stability even for additive
subgroups which need not be submodules. -/
theorem stable_of_same_image (U C : Set (Matrix I I R))
    (same : residue q '' U = residue q '' C)
    (H : AddSubgroup (J → I → S))
    (stable : ∀ A ∈ C, ∀ x ∈ H, diagonal (residue q A) x ∈ H) :
    ∀ A ∈ U, ∀ x ∈ H, diagonal (residue q A) x ∈ H := by
  intro A hA x hx
  have ha : residue q A ∈ residue q '' C := by
    rw [← same]
    exact ⟨A, hA, rfl⟩
  obtain ⟨B, hB, e⟩ := ha
  rw [← e]
  exact stable B hB x hx

/-- In particular the reduction of any invariant integral subgroup
(such as the intersection of the line with the lattice) is U-stable. -/
theorem stable_reduction (U C : Set (Matrix I I R))
    (same : residue q '' U = residue q '' C)
    (H : AddSubgroup (I → O))
    (stable : ∀ A ∈ C, ∀ x ∈ H, extended A x ∈ H) :
    ∀ A ∈ U, ∀ y ∈ reduce q b '' (H : Set (I → O)),
      diagonal (residue q A) y ∈ reduce q b '' (H : Set (I → O)) := by
  rintro A hA _ ⟨x, hx, rfl⟩
  have ha : residue q A ∈ residue q '' C := by
    rw [← same]
    exact ⟨A, hA, rfl⟩
  obtain ⟨B, hB, e⟩ := ha
  exact ⟨extended B x, stable B hB x hx, (reduce_extended q b B x).trans
    (congrArg (fun D => diagonal D (reduce q b x)) e)⟩

end Q473Plus.Exact.Pair2316B

namespace Q473.CE74

open Matrix

theorem block_columns_2323 {R O ι κ : Type*} [CommRing R] [CommRing O]
    [Algebra R O] [Fintype ι] [Fintype κ]
    (β : Module.Basis ι R O) (w : κ → O) (ℓ : O) (n : ℕ)
    (f : ι → ι → Matrix κ κ R)
    (upper : ∀ v : ι × κ → R, ∃ c : O, ∀ a : κ,
      ℓ ^ n ∣ (∑ i, β i * algebraMap R O
        (((Matrix.of fun p q : ι × κ => f p.1 q.1 p.2 q.2) *ᵥ v) (i,a))) - c * w a)
    (j : ι) (k : κ) :
    ∃ c : O, ∀ a : κ, ℓ ^ n ∣
      (∑ i, β i * algebraMap R O (f i j a k)) - c * w a := by
  classical
  obtain ⟨c,hc⟩ := upper (fun q => if q = (j,k) then 1 else 0)
  refine ⟨c, fun a => ?_⟩
  simpa [Matrix.mulVec, dotProduct, mul_ite] using hc a

end Q473.CE74

namespace Q473.CE74.BlockEntry2323

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

private theorem sum_small {ι : Type*} [Fintype ι] (q : R) (x : ι → R)
    (h : ∀ i, ∃ y ∈ IsLocalRing.maximalIdeal R, x i = q * y) :
    ∃ y ∈ IsLocalRing.maximalIdeal R, ∑ i, x i = q * y := by
  choose y hy he using h
  refine ⟨∑ i, y i, Ideal.sum_mem _ (fun i _ => hy i), ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => he i)

theorem block_entry {ι κ : Type*} [Fintype ι] [Fintype κ]
    (β : ι → R) (f : ι → ι → Matrix κ κ R) (w : κ → R)
    (ℓ : R) (hℓ : ℓ ≠ 0) (hnon : ¬ IsUnit ℓ)
    (b n : ℕ) (hbn : b < n) (primitive : ∃ k, IsUnit (w k))
    (lower : ∀ c : R, ∃ z : ι → κ → R, ∀ k,
      ℓ ^ n ∣ ℓ ^ b * (c * w k) -
        ∑ j, ∑ t, (∑ i, β i * f i j k t) * z j t) :
    ∃ j k t, ¬ ∃ y ∈ IsLocalRing.maximalIdeal R,
      (∑ i, β i * f i j k t) = ℓ ^ b * y := by
  classical
  obtain ⟨k, hk⟩ := primitive
  obtain ⟨z, hz⟩ := lower 1
  obtain ⟨r, hr⟩ := hz k
  rw [one_mul, sub_eq_iff_eq_add] at hr
  by_contra! hall
  have hs : ∃ y ∈ IsLocalRing.maximalIdeal R,
      (∑ j, ∑ t, (∑ i, β i * f i j k t) * z j t) = ℓ ^ b * y := by
    apply sum_small
    intro j
    apply sum_small
    intro t
    obtain ⟨y, hy, he⟩ := hall j k t
    refine ⟨z j t * y, (IsLocalRing.maximalIdeal R).mul_mem_left _ hy, ?_⟩
    rw [he]
    ring
  obtain ⟨y, hy, hey⟩ := hs
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hbn
  have hl : ℓ ∈ IsLocalRing.maximalIdeal R := hnon
  have he : w k = ℓ * (ℓ ^ m * r) + y := by
    apply mul_left_cancel₀ (pow_ne_zero b hℓ)
    rw [hr, hey, hm, pow_add, pow_succ ℓ b]
    ring
  have hw : w k ∈ IsLocalRing.maximalIdeal R := by
    rw [he]
    exact (IsLocalRing.maximalIdeal R).add_mem
      ((IsLocalRing.maximalIdeal R).mul_mem_right _ hl) hy
  exact (show ¬ IsUnit (w k) from hw) hk

end Q473.CE74.BlockEntry2323

namespace Q473.CE74.Nearby2323
variable {O L I J : Type*} [CommRing O] [IsDomain O] [Field L]
    [Algebra O L] [IsFractionRing O L] [Fintype J]

theorem normalized (ell : O) (n b : ℕ) (hb : b < n)
    (x : I → I → O) (w : I → O) (r : I) (hr : IsUnit (w r))
    (cols : ∀ j, ∃ t, ∀ i, ell ^ n ∣ x i j - w i * t)
    (p q : I) (hc : x p q ≠ 0) (small : x p q ∣ ell ^ b)
    (least : ∀ i j, x p q ∣ x i j) :
    ∃ (y : I → I → O) (u : I → O), y p q = 1 ∧
      (∀ i j, x i j = x p q * y i j) ∧
      ∀ i j, ell ^ (n-b) ∣ y i j - w i * u j := by
  classical
  choose y hy using least
  obtain ⟨v,hv⟩ := hr.exists_right_inv
  refine ⟨y, fun j => v * y r j, mul_left_cancel₀ hc ?_, hy, ?_⟩
  · rw [mul_one]
    exact (hy p q).symm
  intro i j
  obtain ⟨t,ht⟩ := cols j
  obtain ⟨a,ha⟩ := ht i
  obtain ⟨z,hz⟩ := ht r
  obtain ⟨k,hk⟩ := small
  have hn : ell ^ n = x p q * k * ell ^ (n-b) := by
    rw [← hk, ← pow_add, Nat.add_sub_of_le hb.le]
  refine ⟨k * (a - w i * v * z), mul_left_cancel₀ hc ?_⟩
  calc
    _ = x i j - w i * v * x r j := by rw [hy i j, hy r j]; ring
    _ = (x i j - w i * t) - w i * v * (x r j - w r * t) := by
      linear_combination -(w i * t) * hv
    _ = _ := by rw [ha,hz,hn]; ring

theorem contradiction (ell : O) (n b : ℕ) (hb : b < n)
    (E : Submodule L (I → I → L))
    (beta : J → L) (f : J → I → I → L) (hf : ∀ k, f k ∈ E)
    (x : I → I → O) (hx : (fun i j => algebraMap O L (x i j)) =
      ∑ k, beta k • f k)
    (w : I → O) (r : I) (hr : IsUnit (w r))
    (cols : ∀ j, ∃ t, ∀ i, ell ^ n ∣ x i j - w i * t)
    (p q : I) (hc : x p q ≠ 0) (small : x p q ∣ ell ^ b)
    (least : ∀ i j, x p q ∣ x i j)
    (approx_rank : ∀ y : I → I → O, (fun i j => algebraMap O L (y i j)) ∈ E →
      (∃ i j, IsUnit (y i j)) → ∀ a u : I → O,
      (∀ i j, ell ^ (n-b) ∣ y i j - a i * u j) → False) : False := by
  obtain ⟨y,u,hone,hy,hcong⟩ := normalized ell n b hb x w r hr cols p q hc small least
  have hE : (fun i j => algebraMap O L (x i j)) ∈ E := by
    rw [hx]
    exact E.sum_mem fun k _ => E.smul_mem _ (hf k)
  have hn : algebraMap O L (x p q) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hc
  refine approx_rank y ?_ ⟨p,q,by rw [hone]; exact isUnit_one⟩ w u hcong
  have eq : (fun i j => algebraMap O L (y i j)) =
      (algebraMap O L (x p q))⁻¹ • (fun i j => algebraMap O L (x i j)) := by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hy i j, map_mul, inv_mul_cancel_left₀ hn]
  rw [eq]
  exact E.smul_mem _ hE

end Q473.CE74.Nearby2323

namespace Q473.CE74.Nearby
open Finset
open scoped Matrix

/-- Index by the distinct embeddings of the character-value field.
The operators need not commute on the ambient space. -/
theorem degree {K V J G : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype J] [Nonempty J]
    (g : ℕ) (dim : Module.finrank K V = 2*g)
    (A : G → Module.End K V) (χ : J → G → K) (v : J → V)
    (sep : Function.Injective χ) (nz : ∀ i, v i ≠ 0)
    (eig : ∀ i a, A a (v i) = χ i a • v i) :
    LinearIndependent K v ∧ 1 ≤ Fintype.card J ∧ Fintype.card J ≤ 2*g := by
  classical
  have li : LinearIndependent K v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have isolate : ∀ s : Finset J, i ∉ s → ∃ T : Module.End K V,
        T (v i) = v i ∧ ∀ j ∈ s, T (v j) = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact fun _ => ⟨LinearMap.id, rfl, by simp⟩
      | @insert j s _ ih =>
        intro hi
        have hne : i ≠ j := fun h => hi (Finset.mem_insert.mpr (Or.inl h))
        have hs : i ∉ s := fun h => hi (Finset.mem_insert.mpr (Or.inr h))
        obtain ⟨T, ht, hz⟩ := ih hs
        have hχ : χ i ≠ χ j := fun e => hne (sep e)
        obtain ⟨a, ha⟩ := Function.ne_iff.mp hχ
        let D : Module.End K V := A a - χ j a • LinearMap.id
        refine ⟨(χ i a - χ j a)⁻¹ • (T.comp D), ?_, ?_⟩
        · change (χ i a - χ j a)⁻¹ • T (A a (v i) - χ j a • v i) = v i
          rw [eig, ← sub_smul, map_smul, ht, inv_smul_smul₀ (sub_ne_zero.mpr ha)]
        · intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · simp [D, eig]
          · simp [D, eig, hz k hk]
    obtain ⟨T, ht, hz⟩ := isolate (univ.erase i) (by simp)
    have h := congrArg T hc
    rw [map_sum, map_zero, Finset.sum_eq_single i] at h
    · rw [map_smul, ht] at h
      exact (smul_eq_zero.mp h).resolve_right (nz i)
    · intro j _ hj
      rw [map_smul, hz j (by simp [hj]), smul_zero]
    · simp
  exact ⟨li, Fintype.card_pos, by rw [← dim]; exact li.fintype_card_le_finrank⟩

/-- The normalized vector generates the full intersection with the
valuation lattice, in the same coordinate system as the descended rows. -/
theorem primitive {L I : Type*} [NormedField L] [Fintype I]
    (v : I → L) (hv : v ≠ 0) :
    ∃ (w : I → L) (r : I) (a : L), a ≠ 0 ∧ w = a • v ∧ w r = 1 ∧
      (∀ i, ‖w i‖ ≤ 1) ∧ ∀ t : L, (∀ i, ‖t * w i‖ ≤ 1) ↔ ‖t‖ ≤ 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  obtain ⟨r, _, hr⟩ := univ.exists_max_image (fun i => ‖v i‖) ⟨j, mem_univ j⟩
  have hp := lt_of_lt_of_le (norm_pos_iff.mpr hj) (hr j (mem_univ j))
  have hn := norm_pos_iff.mp hp
  let w := (v r)⁻¹ • v
  have hu : w r = 1 := inv_mul_cancel₀ hn
  have hw : ∀ i, ‖w i‖ ≤ 1 := by
    intro i
    change ‖(v r)⁻¹ * v i‖ ≤ 1
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hp, mul_one]
    exact hr i (mem_univ i)
  refine ⟨w, r, _, inv_ne_zero hn, rfl, hu, hw, fun t => ⟨?_, ?_⟩⟩
  · intro h
    simpa [hu] using h r
  · intro h i
    rw [norm_mul]
    exact mul_le_one₀ h (norm_nonneg _) (hw i)

/-- The descended rows are homogeneous, so normalization keeps every row. -/
theorem descendPrimitive {L I D : Type*} [NormedField L] [Fintype I]
    (row : D → (I → L) →ₗ[L] L)
    (descent : ∃ v, v ≠ 0 ∧ ∀ d, row d v = 0) :
    ∃ (w : I → L) (r : I), w r = 1 ∧ (∀ d, row d w = 0) ∧
      (∀ i, ‖w i‖ ≤ 1) ∧ ∀ t : L, (∀ i, ‖t * w i‖ ≤ 1) ↔ ‖t‖ ≤ 1 := by
  obtain ⟨v, hv, rows⟩ := descent
  obtain ⟨w, r, a, _, he, hu, hw, hl⟩ := primitive v hv
  exact ⟨w, r, hu, fun d => by rw [he, map_smul, rows, smul_zero], hw, hl⟩

variable {J I R O S : Type*} [Fintype J] [Fintype I]
    [CommRing R] [CommRing O] [Algebra R O] [CommRing S]

noncomputable def block (β : Module.Basis J R O) (f : J → J → Matrix I I R)
    (j : J) (a k : I) : O := ∑ i, β i * algebraMap R O (f i j a k)

def Stable (U : Set (Matrix I I S)) (W : Set (J → I → S)) :=
  ∀ A ∈ U, ∀ v ∈ W, (fun j => A *ᵥ v j) ∈ W

open Q473Plus.Exact.Pair2316B

variable {L Ω G D : Type*} [NormedField L] [Field Ω] [Algebra L Ω]
    [Algebra O L] [IsDomain O] [IsLocalRing O] [IsFractionRing O L]

/-- The two inclusions in coordinates of the integral basis. -/
def Inclusions (β : Module.Basis J R O) (w : I → O) (ell : O) (n b : ℕ)
    (f : J → J → Matrix I I R) : Prop :=
  (∀ v : J × I → R, ∃ c : O, ∀ a : I,
    ell ^ n ∣ (∑ i, β i * algebraMap R O
      (((Matrix.of fun p q : J × I => f p.1 q.1 p.2 q.2) *ᵥ v) (i,a))) - c * w a) ∧
  (∀ c : O, ∃ z : J → I → O, ∀ k,
    ell ^ n ∣ ell ^ b * (c * w k) - ∑ j, ∑ t, block β f j k t * z j t)

noncomputable def liftBlock (O : Type*) [CommRing O] [Algebra R O] [Algebra O L]
    (A : Matrix I I R) (i j : I) : L := algebraMap O L (algebraMap R O (A i j))

theorem finish (β : Module.Basis J R O) (ell : O) (he : ell ≠ 0) (hn : ¬ IsUnit ell)
    (n b : ℕ) (hb : b < n) (val : O → WithTop ℕ)
    (dvd : ∀ x y, val x ≤ val y ↔ x ∣ y)
    (E : Submodule L (I → I → L)) (w : I → O) (r : I) (hr : IsUnit (w r))
    (f : J → J → Matrix I I R) (hf : ∀ i j, liftBlock O (f i j) ∈ E)
    (inc : Inclusions β w ell n b f)
    (approx : ∀ y : I → I → O, (fun i j => algebraMap O L (y i j)) ∈ E →
      (∃ i j, IsUnit (y i j)) → ∀ a u : I → O,
      (∀ i j, ell ^ (n-b) ∣ y i j - a i * u j) → False) : False := by
  classical
  let F : J → J → Matrix I I O := fun i j => Matrix.of fun a k => algebraMap R O (f i j a k)
  obtain ⟨j,a,k,hk⟩ := BlockEntry2323.block_entry (fun i => β i) F w ell he hn b n hb
    ⟨r,hr⟩ inc.2
  change ¬ ∃ y ∈ IsLocalRing.maximalIdeal O, block β f j a k = ell ^ b * y at hk
  have small : block β f j a k ∣ ell ^ b := by
    by_contra h
    have lt := lt_of_not_ge (mt (dvd _ _).mp h)
    obtain ⟨z,hz⟩ := (dvd _ _).mp lt.le
    apply hk
    refine ⟨z, ?_, hz⟩
    change ¬ IsUnit z
    intro hu
    apply h
    obtain ⟨u,hu⟩ := hu
    refine ⟨↑(u⁻¹), ?_⟩
    rw [hz, ← hu, mul_assoc]
    simp
  obtain ⟨⟨p,q⟩, _, hmin⟩ := univ.exists_min_image
    (fun t : I × I => val (block β f j t.1 t.2)) ⟨(a,k), mem_univ _⟩
  have least (i t : I) : block β f j p q ∣ block β f j i t :=
    (dvd _ _).mp (hmin (i,t) (mem_univ _))
  have hsmall := dvd_trans (least a k) small
  have hc : block β f j p q ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hsmall
    exact pow_ne_zero b he hsmall
  refine Nearby2323.contradiction ell n b hb E (fun i => algebraMap O L (β i))
    (fun i => liftBlock O (f i j)) (fun i => hf i j) (block β f j) ?_
    w r hr ?_ p q hc hsmall least approx
  · funext i t
    simp only [block, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftBlock]
  · intro t
    obtain ⟨c,hc'⟩ := block_columns_2323 β w ell n f inc.1 j t
    exact ⟨c, fun i => by rw [mul_comm (w i) c]; exact hc' i⟩

def integralLine (w : I → O) : Set (I → O) :=
  {x | ∃ c : O, ∀ i, x i = c * w i}

theorem compose [Nonempty J]
    (g : ℕ) (dim : Module.finrank Ω (I → Ω) = 2*g)
    (A : G → Module.End Ω (I → Ω)) (χ : J → G → Ω) (v : J → I → Ω)
    (sep : Function.Injective χ) (nz : ∀ i, v i ≠ 0)
    (eig : ∀ i a, A a (v i) = χ i a • v i)
    (j₀ : J) (row : D → I → L)
    (eq : ∀ d, ∑ i, row d i • v j₀ i = 0)
    (int : ∀ t : L, ‖t‖ ≤ 1 → ∃ x : O, algebraMap O L x = t)
    (β : Module.Basis J R O) (q : R →+* S)
    (U C : Set (Matrix I I R)) (same : residue q '' U = residue q '' C)
    (preserves : ∀ w : I → O, (∀ d, ∑ i, row d i * algebraMap O L (w i) = 0) →
      ∀ B ∈ C, ∃ c : L, ∀ i, algebraMap O L (extended B w i) =
        c * algebraMap O L (w i))
    (ell : O) (he : ell ≠ 0) (hn : ¬ IsUnit ell) (n b : ℕ) (hb : b < n)
    (val : O → WithTop ℕ) (dvd : ∀ x y, val x ≤ val y ↔ x ∣ y)
    (E : Submodule L (I → I → L))
    (hyp : 1 ≤ Fintype.card J → Fintype.card J ≤ 2*g →
      ∀ w : I → O, Stable (residue q '' U) (reduce q β '' integralLine w) →
        ∃ f : J → J → Matrix I I R, (∀ i j, liftBlock O (f i j) ∈ E) ∧
          Inclusions β w ell n b f)
    (approx : ∀ y : I → I → O, (fun i j => algebraMap O L (y i j)) ∈ E →
      (∃ i j, IsUnit (y i j)) → ∀ a u : I → O,
      (∀ i j, ell ^ (n-b) ∣ y i j - a i * u j) → False) : False := by
  obtain ⟨_,lo,hi⟩ := degree g dim A χ v sep nz eig
  obtain ⟨_,y,hy,rows⟩ := Rows2309.descent row (v j₀) (nz j₀) eq
  obtain ⟨z,r,a,_,ha,hr,hz,_⟩ := primitive y hy
  choose w hw using fun i => int (z i) (hz i)
  have unit : w r = 1 := (IsFractionRing.injective O L) (by rw [hw, hr, map_one])
  have rel (d : D) : ∑ i, row d i * algebraMap O L (w i) = 0 := by
    simp only [hw, ha, Pi.smul_apply, smul_eq_mul]
    calc
      _ = a * ∑ i, row d i * y i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = 0 := by rw [rows, mul_zero]
  have stable : Stable (residue q '' U) (reduce q β '' integralLine w) := by
    rw [same]
    rintro _ ⟨B,hB,rfl⟩ _ ⟨x,hx,rfl⟩
    refine ⟨extended B x, ?_, reduce_extended q β B x⟩
    obtain ⟨t,ht⟩ := hx
    obtain ⟨c,hc⟩ := preserves w rel B hB
    have act (i : I) : extended B w i = extended B w r * w i := by
      apply IsFractionRing.injective O L
      rw [map_mul, hc i, hc r, unit, map_one, mul_one]
    refine ⟨t * extended B w r, fun i => ?_⟩
    rw [mul_assoc, ← act i]
    simp only [extended, ht, Algebra.smul_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  obtain ⟨f,hf,inc⟩ := hyp lo hi w stable
  exact finish β ell he hn n b hb val dvd E w r (by rw [unit]; exact isUnit_one)
    f hf inc approx

end Q473.CE74.Nearby
#print axioms Q473.CE74.Nearby.compose
