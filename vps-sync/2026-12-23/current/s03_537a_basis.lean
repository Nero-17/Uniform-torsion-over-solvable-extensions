import Mathlib

namespace Q473Plus.Paper537.Basis
variable {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
variable (q : R) (a b c : Fin m)

def embed : (Fin m → R) →ₗ[R] (Fin m → R) where
  toFun x i := if i = a ∨ i = b then x i else
    q * x i + if i = c then x a else 0
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r x := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

def unitVec (i : Fin m) : Fin m → R := fun j => if j = i then 1 else 0

theorem basis_spec (hq : q ≠ 0) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    Function.Injective (embed q a b c) ∧
    (∀ v : Fin m → R, ∃ w, embed q a b c w = q • v) ∧
    LinearMap.range (embed q a b c) =
      Submodule.span R {unitVec a + unitVec c, unitVec b} ⊔
      LinearMap.range (q • (LinearMap.id : (Fin m → R) →ₗ[R] (Fin m → R))) := by
  have cover (v : Fin m → R) : ∃ w, embed q a b c w = q • v := by
    refine ⟨fun i => if i = a ∨ i = b then q * v i else
      v i - (if i = c then v a else 0), ?_⟩
    funext i
    simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      eq_self, true_or, ↓reduceIte]
    split_ifs <;> ring
  refine ⟨?_, cover, le_antisymm ?_ ?_⟩
  · intro x y h
    have ha : x a = y a := by simpa [embed] using congrFun h a
    funext i
    have hi := congrFun h i
    by_cases e : i = a ∨ i = b
    · simpa [embed, e] using hi
    · simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, if_neg e, ha] at hi
      exact mul_left_cancel₀ hq (add_right_cancel hi)
  · rintro _ ⟨x, rfl⟩
    let u : Fin m → R := fun i => if i = a ∨ i = b then 0 else x i
    refine Submodule.mem_sup.mpr ⟨x a • (unitVec a + unitVec c) + x b • unitVec b,
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))),
      q • u, ⟨u, rfl⟩, ?_⟩
    funext i
    by_cases ia : i = a
    · subst i
      simp [embed, unitVec, u, hab, Ne.symm hca]
    by_cases ib : i = b
    · subst i
      simp [embed, unitVec, u, Ne.symm hab, Ne.symm hcb]
    by_cases ic : i = c <;> simp [embed, unitVec, u, ia, ib, ic, hca, hcb, add_comm]
  · refine sup_le (Submodule.span_le.mpr ?_) ?_
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · refine ⟨unitVec a, ?_⟩
        funext i
        by_cases ia : i = a
        · subst i
          simp [embed, unitVec, Ne.symm hca]
        by_cases ib : i = b
        · subst i
          simp [embed, unitVec, Ne.symm hcb]
        simp [embed, unitVec, ia, ib]
      · have he : z = unitVec b := hz
        subst z
        refine ⟨unitVec b, ?_⟩
        funext i
        by_cases ib : i = b <;> simp [embed, unitVec, ib, hab]
    · rintro _ ⟨v, rfl⟩
      exact cover v

theorem two_blocks {p n : ℕ} [Fact p.Prime] (hn : 3 ≤ n) :
    let a : Fin (n+n) := ⟨n-1, by omega⟩
    let b : Fin (n+n) := ⟨(n+1)/2-1, by omega⟩
    let c : Fin (n+n) := ⟨n, by omega⟩
    ∃ B : (Fin (n+n) → ℤ_[p]) →ₗ[ℤ_[p]] (Fin (n+n) → ℤ_[p]),
      Function.Injective B ∧ (∀ v, ∃ w, B w = (p : ℤ_[p]) • v) ∧
      LinearMap.range B =
        Submodule.span ℤ_[p] {unitVec a + unitVec c, unitVec b} ⊔
        LinearMap.range ((p : ℤ_[p]) • (LinearMap.id :
          (Fin (n+n) → ℤ_[p]) →ₗ[ℤ_[p]] (Fin (n+n) → ℤ_[p]))) := by
  dsimp only
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨_, basis_spec (m := n+n) (p : ℤ_[p]) ⟨n-1, by omega⟩ ⟨(n+1)/2-1, by omega⟩
    ⟨n, by omega⟩ hp ?_ ?_ ?_⟩ <;> intro h <;> have e := congrArg Fin.val h <;>
    simp only [Fin.val_mk] at e <;> omega

end Q473Plus.Paper537.Basis
