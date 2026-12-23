import Mathlib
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

variable (q : R →+* S) (b : Module.Basis J R O)

/-- Use the residue homomorphism modulo ℓ^n for q. -/
noncomputable def reduce (x : I → O) (j : J) (i : I) : S :=
  q (blocks b x j i)

noncomputable def reduceAdd : (I → O) →+ (J → I → S) where
  toFun := reduce q b
  map_zero' := by ext j i; simp [reduce]
  map_add' x y := by ext j i; simp [reduce]

theorem reduce_surjective (hq : Function.Surjective q) :
    Function.Surjective (reduceAdd (I := I) q b) := by
  intro y
  choose z hz using fun j i => hq (y j i)
  refine ⟨(blocks b).symm z, ?_⟩
  change reduce q b ((blocks b).symm z) = y
  funext j i
  simpa only [reduce, LinearEquiv.apply_symm_apply] using hz j i

end Q473Plus.Exact.Pair2316B

namespace Q473Plus.Exact.Pair2316B

variable {R S O I J : Type*} [CommRing R] [CommRing S] [CommRing O]
    [Algebra R O] [Fintype I] [Fintype J]
    (q : R →+* S) (β : Module.Basis J R O) (l : R) (n : ℕ)
    (hq : ∀ r, q r = 0 ↔ l ^ n ∣ r)

include hq in
theorem coordinate_iff (x : O) :
    (∀ j, q (β.equivFun x j) = 0) ↔ (algebraMap R O l) ^ n ∣ x := by
  rw [← map_pow]
  constructor
  · intro h
    choose z hz using fun j => (hq _).mp (h j)
    refine ⟨β.equivFun.symm z, ?_⟩
    rw [← Algebra.smul_def]
    apply β.equivFun.injective
    rw [map_smul, LinearEquiv.apply_symm_apply]
    exact funext hz
  · rintro ⟨y, rfl⟩ j
    rw [← Algebra.smul_def, map_smul]
    exact (hq _).mpr ⟨β.equivFun y j, rfl⟩

include hq in
theorem reduce_eq_zero_iff (x : I → O) :
    reduce q β x = 0 ↔ ∀ i, (algebraMap R O l) ^ n ∣ x i := by
  constructor
  · intro h i
    apply (coordinate_iff q β l n hq (x i)).mp
    exact fun j => congrFun (congrFun h j) i
  · intro h
    funext j i
    exact (coordinate_iff q β l n hq (x i)).mpr (h i) j

include hq in
theorem reduce_eq_iff (x y : I → O) :
    reduce q β x = reduce q β y ↔ ∀ i, (algebraMap R O l) ^ n ∣ x i - y i := by
  change reduceAdd q β x = reduceAdd q β y ↔ _
  rw [← sub_eq_zero, ← map_sub]
  exact reduce_eq_zero_iff q β l n hq (x - y)

include hq in
theorem reduce_ker :
    ((reduceAdd (I := I) q β).ker : Set (I → O)) =
      Set.range (fun y : I → O => (algebraMap R O l) ^ n • y) := by
  ext x
  change reduce q β x = 0 ↔ _
  rw [reduce_eq_zero_iff q β l n hq]
  constructor
  · intro h
    choose y hy using h
    refine ⟨y, ?_⟩
    funext i
    exact (hy i).symm
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, rfl⟩

noncomputable def lineImage (w : I → O) : AddSubgroup (J → I → S) :=
  AddMonoidHom.range ((reduceAdd q β).comp
    ({ toFun := fun c : O => fun i => c * w i
       map_zero' := by ext; simp
       map_add' := by intros; ext; simp [add_mul] } : O →+ (I → O)))

theorem mem_lineImage (w : I → O) (v : J → I → S) :
    v ∈ lineImage q β w ↔ ∃ c : O, reduce q β (fun i => c * w i) = v := Iff.rfl

end Q473Plus.Exact.Pair2316B
