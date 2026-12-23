import Q473Plus.Exact.CharacterClosure

namespace Q473Plus.Exact.Transfer308
open Module Matrix
noncomputable section
variable {p m : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℤ_[p])) (h : ℕ)
    (E : A ≃+ (Fin m → PadicCharacters p))

def fixed : AddSubgroup A :=
  (characterFixed H h).comap E.toAddMonoidHom

theorem fixed_iff (x : A) :
    x ∈ fixed H h E ↔ ∀ g ∈ closedLevel H h,
      (fun i => ∑ j, g.val.val i j • E x j) = E x :=
  character_closure H h (E x)

def transport : fixed H h E ≃+ characterFixed H h where
  toFun x := ⟨E x.val, x.property⟩
  invFun y := ⟨E.symm y.val, by
    change E (E.symm y.val) ∈ characterFixed H h
    rw [E.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (E.symm_apply_apply x.val)
  right_inv y := Subtype.ext (E.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add E x.val y.val)

def duality : fixed H h E ≃+
    (((Fin m → ℤ_[p]) ⧸ integralCoinvariants H h) →ₗ[ℤ_[p]] PadicCharacters p) :=
  (transport H h E).trans (character_fixed_equiv H h)

theorem closed_sum :
    IsClosed (integralCoinvariants H h : Set (Fin m → ℤ_[p])) :=
  (Submodule.isCompact_of_fg (IsNoetherian.noetherian (integralCoinvariants H h))).isClosed

theorem ordered [Finite (fixed H h E)] :
    ∃ (b : Basis (Fin m) ℤ_[p] (Fin m → ℤ_[p])) (e : Fin m → ℕ),
      Monotone e ∧ (∀ i j, i ≤ j → e j = 0 → e i = 0) ∧
      integralCoinvariants H h =
        Submodule.span ℤ_[p] (Set.range fun i => (p : ℤ_[p]) ^ e i • b i) ∧
      Nonempty (fixed H h E ≃+ (∀ i, ZMod (p ^ e i))) := by
  letI : Finite (characterFixed H h) := Finite.of_surjective _ (transport H h E).surjective
  obtain ⟨b, e, he, hs, ⟨u⟩⟩ := character_ordered H h
  refine ⟨b, e, he, ?_, hs, ⟨(transport H h E).trans u⟩⟩
  intro i j hij hj
  exact Nat.eq_zero_of_le_zero ((he hij).trans_eq hj)

#print axioms fixed_iff
#print axioms duality
#print axioms closed_sum
#print axioms ordered
end
end Q473Plus.Exact.Transfer308
