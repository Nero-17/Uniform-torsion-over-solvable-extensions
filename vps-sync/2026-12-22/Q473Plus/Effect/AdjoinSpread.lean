import Q473Plus.Effect.SpreadDenom
namespace Q473Plus.Effect
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 3000
theorem spread_adjoin_generators {A K S ι J : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [CommRing S] [Algebra A S]
    [Fintype ι] (y : J → S) (x : ι → S)
    (hx : ∀ i, IsIntegral (Algebra.adjoin K (Set.range (fun j => algebraMap S (S ⊗[A] K) (y j))))
      (algebraMap S (S ⊗[A] K) (x i))) :
    ∃ a : A, a ≠ 0 ∧ ∀ i, IsIntegral (Algebra.adjoin A (Set.range y)) (a • x i) := by
  let T := S ⊗[A] K
  let B := Algebra.adjoin A (Set.range y)
  let L := Algebra.adjoin K (Set.range (fun j => algebraMap S T (y j)))
  let : IsScalarTower B S T := by infer_instance
  have scalar (a : A) : algebraMap B T (algebraMap A B a) =
      algebraMap K T (algebraMap A K a) := by
    change algebraMap S T (algebraMap A S a) = _
    rw [← IsScalarTower.algebraMap_apply A S T,← IsScalarTower.algebraMap_apply A K T]
  have contained (b : B) : algebraMap B T b ∈ L := by
    change algebraMap S T b.val ∈ L
    obtain ⟨u,hu⟩ := b
    change algebraMap S T u ∈ L
    induction hu using Algebra.adjoin_induction with
    | mem v hv =>
      obtain ⟨j,rfl⟩ := hv
      exact Algebra.subset_adjoin ⟨j,rfl⟩
    | algebraMap a => rw [← IsScalarTower.algebraMap_apply A S T, IsScalarTower.algebraMap_apply A K T]; exact L.algebraMap_mem _
    | add a b _ _ ha hb => rw [map_add]; exact L.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact L.mul_mem ha hb
  let : Algebra B L := ((algebraMap B T).codRestrict L.toSubring contained).toAlgebra
  let : IsScalarTower B L T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let M := Algebra.algebraMapSubmonoid B A⁰
  let : IsLocalization (Algebra.algebraMapSubmonoid S M) T := by
    unfold M
    rw [Algebra.algebraMapSubmonoid_map_map]
    infer_instance
  let : IsLocalization M L := by
    rw [isLocalization_iff]
    refine ⟨?_,?_,?_⟩
    · rintro ⟨_,a,ha,rfl⟩
      change IsUnit (algebraMap B L (algebraMap A B a))
      have h : algebraMap B L (algebraMap A B a) = algebraMap K L (algebraMap A K a) :=
        Subtype.ext (scalar a)
      rw [h]
      exact (IsLocalization.map_units K (⟨a,ha⟩ : A⁰)).map _
    · intro z
      have aux : ∃ m : M, ∃ b : B, z.val * algebraMap B T m.val = algebraMap B T b := by
        obtain ⟨w,hw⟩ := z
        change ∃ m : M, ∃ b : B, w * algebraMap B T m.val = algebraMap B T b
        induction hw using Algebra.adjoin_induction with
        | mem v hv =>
          obtain ⟨j,rfl⟩ := hv
          exact ⟨1,⟨y j,Algebra.subset_adjoin ⟨j,rfl⟩⟩, by rw [Submonoid.coe_one,map_one,mul_one]; rfl⟩
        | algebraMap k =>
          obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj A⁰ k
          refine ⟨⟨algebraMap A B b.val, b.val,b.property,rfl⟩,algebraMap A B a,?_⟩
          change algebraMap K T k * algebraMap B T (algebraMap A B b.val) = _
          rw [scalar,scalar,← map_mul,h]
        | add v w _ _ hv hw =>
          obtain ⟨m,b,hb⟩ := hv
          obtain ⟨n,c,hc⟩ := hw
          refine ⟨m*n,b*n.val+c*m.val,?_⟩
          rw [Submonoid.coe_mul,map_mul,map_add,map_mul,map_mul,← hb,← hc]
          ring
        | mul v w _ _ hv hw =>
          obtain ⟨m,b,hb⟩ := hv
          obtain ⟨n,c,hc⟩ := hw
          refine ⟨m*n,b*c,?_⟩
          rw [Submonoid.coe_mul,map_mul,map_mul,← hb,← hc]
          ring
      obtain ⟨m,b,e⟩ := aux
      exact ⟨(b,m),Subtype.ext e⟩
    · intro b c eq
      have e : algebraMap S T b.val = algebraMap S T c.val := congrArg Subtype.val eq
      obtain ⟨⟨_,m,hm,rfl⟩,h⟩ :=
        (IsLocalization.eq_iff_exists (Algebra.algebraMapSubmonoid S M) T).mp e
      exact ⟨⟨m,hm⟩,Subtype.ext h⟩
  exact spread_integral_generators (B := B) (L := L) (T := T) x hx
#print axioms spread_adjoin_generators
end Q473Plus.Effect
