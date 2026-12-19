import Q473.Polar.Order
import Q473.Polar.Gram

/-!
# Finite ring types from integral pairings and lattice indices

The coordinates are taken in a rational basis of short integral vectors.
The table gives multiplication on the rational space, while the additive
range of the coordinate map records the integral structure.
-/

namespace Q473.Polar

/-- The integral span of the chosen coordinate basis. -/
def integralCoordinates (n : ℕ) : AddSubgroup (Fin n → ℚ) :=
  AddMonoidHom.range
    ({ toFun := fun x i => (x i : ℚ)
       map_zero' := by ext i; simp
       map_add' := by intro x y; ext i; simp } : (Fin n → ℤ) →+ (Fin n → ℚ))

theorem integralCoordinates_fg (n : ℕ) : AddGroup.FG (integralCoordinates n) := by
  haveI : AddGroup.FG (Fin n → ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
  unfold integralCoordinates
  exact AddGroup.fg_of_surjective (AddMonoidHom.rangeRestrict_surjective _)

/-- Multiplication obtained by bilinear extension of a rational table. -/
def tableMul {n : ℕ} (table : Fin n → Fin n → Fin n → ℚ)
    (x y : Fin n → ℚ) : Fin n → ℚ :=
  fun k => ∑ i, ∑ j, x i * y j * table i j k

/-- All pairs of rational multiplication tables and additive lattices
admitted by the three bounds. -/
def boundedRingData (n : ℕ) (gramBound tripleBound : ℤ) (indexBound : ℕ) :
    Set ((Fin n → Fin n → Fin n → ℚ) × AddSubgroup (Fin n → ℚ)) :=
  {table : Fin n → Fin n → Fin n → ℚ |
    ∃ (gram : Matrix (Fin n) (Fin n) ℤ) (triple : Fin n → Fin n → Fin n → ℤ),
      gram.det ≠ 0 ∧
      (∀ i j, |gram i j| ≤ gramBound) ∧
      (∀ i j k, |triple i j k| ≤ tripleBound) ∧
      ∀ i j, ((Int.castRingHom ℚ).mapMatrix gram).mulVec (table i j) =
        fun k => (triple i j k : ℚ)} ×ˢ
  {M : AddSubgroup (Fin n → ℚ) | integralCoordinates n ≤ M ∧
    0 < (integralCoordinates n).relIndex M ∧
    (integralCoordinates n).relIndex M ≤ indexBound}

theorem finite_boundedRingData (n : ℕ) (gramBound tripleBound : ℤ) (indexBound : ℕ) :
    (boundedRingData n gramBound tripleBound indexBound).Finite := by
  haveI : AddGroup.FG (integralCoordinates n) := integralCoordinates_fg n
  haveI : HasUniqueDiv (Fin n → ℚ) := HasUniqueDiv.of_module_rat _
  exact (finite_rational_multiplication_tables n gramBound tripleBound).prod
    (finite_overlattices_of_relIndex_le (integralCoordinates n) indexBound)

/-- Two rings with the same lattice and table are isomorphic by the
unique correspondence between elements with the same coordinates. -/
theorem ringEquiv_of_equal_coordinates {n : ℕ} {R S : Type*} [Ring R] [Ring S]
    (table : Fin n → Fin n → Fin n → ℚ)
    (f : R →+ (Fin n → ℚ)) (g : S →+ (Fin n → ℚ))
    (hf : Function.Injective f) (hg : Function.Injective g)
    (himage : f.range = g.range)
    (hmul_f : ∀ x y, f (x * y) = tableMul table (f x) (f y))
    (hmul_g : ∀ x y, g (x * y) = tableMul table (g x) (g y)) :
    ∃ e : R ≃+* S, ∀ x, g (e x) = f x := by
  have forward (x : R) : ∃ y, g y = f x := by
    apply AddMonoidHom.mem_range.mp
    rw [← himage]
    exact ⟨x, rfl⟩
  have backward (y : S) : ∃ x, f x = g y := by
    apply AddMonoidHom.mem_range.mp
    rw [himage]
    exact ⟨y, rfl⟩
  choose toS htoS using forward
  choose toR htoR using backward
  refine ⟨{
    toFun := toS
    invFun := toR
    left_inv := fun x => hf ((htoR (toS x)).trans (htoS x))
    right_inv := fun y => hg ((htoS (toR y)).trans (htoR y))
    map_add' := by
      intro x y
      apply hg
      rw [htoS, map_add, map_add, htoS, htoS]
    map_mul' := by
      intro x y
      apply hg
      rw [htoS, hmul_f, hmul_g, htoS, htoS]
  }, htoS⟩

/-- A family of rings with bounded coordinate data admits finitely many
representatives up to ring isomorphism, chosen from the given family. -/
theorem finite_ring_representatives {ι : Type*} {n : ℕ}
    (R : ι → Type*) [∀ i, Ring (R i)]
    (table : ι → Fin n → Fin n → Fin n → ℚ)
    (coordinates : ∀ i, R i →+ (Fin n → ℚ))
    (hinj : ∀ i, Function.Injective (coordinates i))
    (hmul : ∀ i x y, coordinates i (x * y) =
      tableMul (table i) (coordinates i x) (coordinates i y))
    (gramBound tripleBound : ℤ) (indexBound : ℕ)
    (hbound : ∀ i, (table i, (coordinates i).range) ∈
      boundedRingData n gramBound tripleBound indexBound) :
    ∃ s : Set ι, s.Finite ∧ ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j) := by
  let data (i : ι) := (table i, (coordinates i).range)
  have hfin : (data '' Set.univ).Finite := by
    apply (finite_boundedRingData n gramBound tripleBound indexBound).subset
    rintro _ ⟨i, _, rfl⟩
    exact hbound i
  obtain ⟨s, _, hs, he⟩ := hfin.exists_subset_finite_image_eq (f := data)
    (s := Set.univ) (Set.Subset.refl _)
  refine ⟨s, hs, fun i => ?_⟩
  have hi : data i ∈ data '' s := by
    rw [he]
    exact ⟨i, Set.mem_univ i, rfl⟩
  obtain ⟨j, hj, heq⟩ := hi
  have ht : table j = table i := congrArg Prod.fst heq
  have hr : (coordinates i).range = (coordinates j).range := congrArg Prod.snd heq.symm
  have hmul_j := hmul j
  rw [ht] at hmul_j
  obtain ⟨e, _⟩ := ringEquiv_of_equal_coordinates (table i)
    (coordinates i) (coordinates j) (hinj i) (hinj j) hr (hmul i) hmul_j
  exact ⟨j, hj, ⟨e⟩⟩

section Basis

variable {n : ℕ} {A R : Type*} [Ring A] [Algebra ℚ A] [Ring R]

/-- Multiplication on a rational algebra in terms of products of basis elements. -/
theorem basis_coordinates_mul (b : Module.Basis (Fin n) ℚ A) (x y : A) :
    b.equivFun (x * y) =
      tableMul (fun i j => b.equivFun (b i * b j)) (b.equivFun x) (b.equivFun y) := by
  funext k
  conv_lhs => rw [← b.sum_equivFun x, ← b.sum_equivFun y, Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum, Finset.sum_apply, tableMul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, map_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The functionals can be the pairings against the individual short vectors. -/
theorem basis_product_pairings (b : Module.Basis (Fin n) ℚ A)
    (pair : Fin n → A →ₗ[ℚ] ℚ)
    (gram : Matrix (Fin n) (Fin n) ℤ) (triple : Fin n → Fin n → Fin n → ℤ)
    (hgram : ∀ k l, pair k (b l) = (gram k l : ℚ))
    (htriple : ∀ i j k, pair k (b i * b j) = (triple i j k : ℚ)) (i j : Fin n) :
    ((Int.castRingHom ℚ).mapMatrix gram).mulVec (b.equivFun (b i * b j)) =
      fun k => (triple i j k : ℚ) := by
  funext k
  change ∑ l, (gram k l : ℚ) * b.equivFun (b i * b j) l = (triple i j k : ℚ)
  conv_rhs => rw [← htriple i j k, ← b.sum_equivFun (b i * b j), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, hgram, smul_eq_mul, mul_comm]

/-- Coordinates of a ring mapped into a rational algebra. -/
noncomputable def ringCoordinates (b : Module.Basis (Fin n) ℚ A) (f : R →+* A) :
    R →+ (Fin n → ℚ) :=
  b.equivFun.toLinearMap.toAddMonoidHom.comp f.toAddMonoidHom

theorem integralCoordinates_le_range (b : Module.Basis (Fin n) ℚ A)
    (f : R →+* A) (hb : ∀ i, ∃ x, f x = b i) :
    integralCoordinates n ≤ (ringCoordinates b f).range := by
  choose v hv using hb
  rintro _ ⟨a, rfl⟩
  refine ⟨∑ i, a i • v i, ?_⟩
  change b.equivFun (f (∑ i, a i • v i)) = fun i => (a i : ℚ)
  apply b.equivFun.symm.injective
  rw [b.equivFun.symm_apply_apply, b.equivFun_symm_apply]
  simp only [map_sum, map_zsmul, hv, Int.cast_smul_eq_zsmul]

end Basis

/-- Ring representatives from bounded pairings on rational bases lying
in the given rings. No formula for multiplication on arbitrary inputs
is assumed. The relative index is taken in the coordinate lattice. -/
theorem finite_ring_representatives_of_bases {ι : Type*} {n : ℕ}
    (R A : ι → Type*) [∀ i, Ring (R i)] [∀ i, Ring (A i)] [∀ i, Algebra ℚ (A i)]
    (b : ∀ i, Module.Basis (Fin n) ℚ (A i)) (f : ∀ i, R i →+* A i)
    (hinj : ∀ i, Function.Injective (f i)) (hb : ∀ i k, ∃ x, f i x = b i k)
    (pair : ∀ i, Fin n → A i →ₗ[ℚ] ℚ)
    (gram : ι → Matrix (Fin n) (Fin n) ℤ) (triple : ι → Fin n → Fin n → Fin n → ℤ)
    (hgram : ∀ i k l, pair i k (b i l) = (gram i k l : ℚ))
    (htriple : ∀ i j k l, pair i l (b i j * b i k) = (triple i j k l : ℚ))
    (hdet : ∀ i, (gram i).det ≠ 0)
    (gramBound tripleBound : ℤ) (indexBound : ℕ)
    (hg : ∀ i k l, |gram i k l| ≤ gramBound)
    (ht : ∀ i j k l, |triple i j k l| ≤ tripleBound)
    (hindex : ∀ i, (integralCoordinates n).relIndex
      (ringCoordinates (b i) (f i)).range ∈ Set.Icc 1 indexBound) :
    ∃ s : Set ι, s.Finite ∧ ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j) := by
  refine finite_ring_representatives R (fun i j k => (b i).equivFun (b i j * b i k))
    (fun i => ringCoordinates (b i) (f i)) ?_ ?_ gramBound tripleBound indexBound ?_
  · exact fun i => (b i).equivFun.injective.comp (hinj i)
  · intro i x y
    change (b i).equivFun (f i (x * y)) = _
    rw [map_mul]
    exact basis_coordinates_mul (b i) (f i x) (f i y)
  · intro i
    exact ⟨⟨gram i, triple i, hdet i, hg i, ht i,
      basis_product_pairings (b i) (pair i) (gram i) (triple i) (hgram i) (htriple i)⟩,
      integralCoordinates_le_range (b i) (f i) (hb i), (hindex i).1, (hindex i).2⟩

end Q473.Polar
