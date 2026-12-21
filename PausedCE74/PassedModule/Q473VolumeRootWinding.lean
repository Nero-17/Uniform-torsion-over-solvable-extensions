import Q473VolumeReturn

namespace Q473.Volume

def windingRootMap (ι : Type) (m : ℕ) : (ι → ℤ) →+ (ι → ℤ) where
  toFun x := m • x
  map_zero' := smul_zero _
  map_add' x y := smul_add _ x y

theorem root_winding_kernel {ι : Type} (H : AddSubgroup (ι → ℤ))
    [Finite ((ι → ℤ) ⧸ H)] :
    ∃ m : ℕ, 0 < m ∧
      ∃ q : ((ι → ℤ) ⧸ (windingRootMap ι m).range) →+ ((ι → ℤ) ⧸ H),
        Function.Surjective q ∧
        q.ker = H.map (QuotientAddGroup.mk' (windingRootMap ι m).range) ∧
        (∀ x, q ((QuotientAddGroup.mk' (windingRootMap ι m).range) x) =
          (QuotientAddGroup.mk' H) x) ∧
        ∀ v (n : ℕ) (x : (ι → ℤ) ⧸ H),
          (fun y : (ι → ℤ) ⧸ H => y + QuotientAddGroup.mk v)^[n] x = x ↔
          (QuotientAddGroup.mk' (windingRootMap ι m).range) (n • v) ∈ q.ker := by
  let m := Nat.card ((ι → ℤ) ⧸ H)
  let M := (windingRootMap ι m).range
  have sub : M ≤ H := by
    rintro _ ⟨x,rfl⟩
    change m • x ∈ H
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change (QuotientAddGroup.mk' H) (m • x) = 0
    rw [map_nsmul]
    exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp
      (addOrderOf_dvd_natCard ((QuotientAddGroup.mk' H) x))
  let q := QuotientAddGroup.lift M (QuotientAddGroup.mk' H) (by
    intro x hx
    change (QuotientAddGroup.mk' H) x = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr (sub hx))
  have act (x : ι → ℤ) : q ((QuotientAddGroup.mk' M) x) =
      (QuotientAddGroup.mk' H) x := rfl
  refine ⟨m, Nat.card_pos, q, ?_, ?_, act, ?_⟩
  · intro y
    refine QuotientAddGroup.induction_on y ?_
    intro x
    exact ⟨_, act x⟩
  · ext y
    constructor
    · refine QuotientAddGroup.induction_on y ?_
      intro x hx
      exact ⟨x, (QuotientAddGroup.eq_zero_iff x).mp
        (show (QuotientAddGroup.mk' H) x = 0 from hx), rfl⟩
    · rintro ⟨z,hz,rfl⟩
      change q ((QuotientAddGroup.mk' M) z) = 0
      rw [act]
      exact (QuotientAddGroup.eq_zero_iff _).mpr hz
  · intro v n x
    rw [winding_return_iff]
    change n • v ∈ H ↔ q ((QuotientAddGroup.mk' M) (n • v)) = 0
    rw [act]
    exact (QuotientAddGroup.eq_zero_iff _).symm

end Q473.Volume

