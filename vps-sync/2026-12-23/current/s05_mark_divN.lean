import Mathlib

noncomputable section
namespace Q473.MarkDivN

def times (A : Type*) [AddCommGroup A] (N : ℕ) : A →+ A where
  toFun a := N • a
  map_zero' := smul_zero N
  map_add' a b := smul_add N a b

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Λ : AddSubgroup V) (N : ℕ) (hN : 0 < N)

private theorem cancel_left (h : 0 < N) (x : V) :
    N • ((N : ℚ)⁻¹ • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by exact_mod_cast h.ne')]

private theorem cancel_right (h : 0 < N) (x : V) :
    (N : ℚ)⁻¹ • (N • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by exact_mod_cast h.ne')]

def divide (h : 0 < N) : Λ →+ (times (V ⧸ Λ) N).ker where
  toFun x := ⟨QuotientAddGroup.mk' Λ ((N : ℚ)⁻¹ • x.val), by
    change N • (QuotientAddGroup.mk' Λ ((N : ℚ)⁻¹ • x.val)) = 0
    rw [← map_nsmul, cancel_left N h]
    exact (QuotientAddGroup.eq_zero_iff _).mpr x.property⟩
  map_zero' := by
    apply Subtype.ext
    change QuotientAddGroup.mk' Λ ((N : ℚ)⁻¹ • (0 : V)) = 0
    rw [smul_zero, map_zero]
  map_add' x y := by
    apply Subtype.ext
    exact (congrArg (QuotientAddGroup.mk' Λ) (smul_add (N : ℚ)⁻¹ x.val y.val)).trans
      (map_add (QuotientAddGroup.mk' Λ) _ _)

include hN in
theorem kernel : (times Λ N).range = (divide Λ N hN).ker := by
  ext x
  rw [AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    change QuotientAddGroup.mk' Λ ((N : ℚ)⁻¹ • (N • y.val)) = 0
    rw [cancel_right N hN]
    exact (QuotientAddGroup.eq_zero_iff _).mpr y.property
  · intro hx
    have hz : (QuotientAddGroup.mk ((N : ℚ)⁻¹ • x.val) : V ⧸ Λ) = 0 :=
      congrArg (fun a : (times (V ⧸ Λ) N).ker => a.val) hx
    exact ⟨⟨_, (QuotientAddGroup.eq_zero_iff _).mp hz⟩, Subtype.ext (cancel_left N hN x.val)⟩

include hN in
theorem onto : Function.Surjective (divide Λ N hN) := by
  rintro ⟨q, hq⟩
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective Λ q
  change N • (QuotientAddGroup.mk' Λ v) = 0 at hq
  rw [← map_nsmul] at hq
  have hv : N • v ∈ Λ := (QuotientAddGroup.eq_zero_iff _).mp hq
  refine ⟨⟨N • v, hv⟩, Subtype.ext ?_⟩
  exact congrArg (QuotientAddGroup.mk' Λ) (cancel_right N hN v)

def levelEquiv (h : 0 < N) :
    (Λ ⧸ (times Λ N).range) ≃+ (times (V ⧸ Λ) N).ker :=
  (QuotientAddGroup.quotientAddEquivOfEq (kernel Λ N h)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (divide Λ N h) (onto Λ N h))

theorem levelEquiv_mk (x : Λ) :
    (levelEquiv Λ N hN (QuotientAddGroup.mk x)).val =
      QuotientAddGroup.mk ((N : ℚ)⁻¹ • x.val) := rfl

end Q473.MarkDivN
