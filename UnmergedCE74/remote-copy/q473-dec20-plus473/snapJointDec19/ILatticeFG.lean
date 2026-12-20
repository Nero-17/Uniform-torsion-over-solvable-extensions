import ILatticeCompact

namespace Q473.ITateProd

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]

theorem tower_approx {I : Type*} (f : (I → ℤ_[p]) →ₗ[ℤ_[p]] tower ℤ_[p] p M)
    (first : ∀ x : tower ℤ_[p] p M, ∃ c, (f c).val 1 = x.val 1)
    (x : tower ℤ_[p] p M) (n : ℕ) : ∃ c, (f c).val n = x.val n := by
  induction n generalizing x with
  | zero => exact ⟨0, (f 0).property.1.trans x.property.1.symm⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := first x
    let y : tower ℤ_[p] p M :=
      ⟨fun k => (x - f a).val (k+1), by
        change x.val 1 - (f a).val 1 = 0
        exact sub_eq_zero.mpr ha.symm, fun k => (x - f a).property.2 (k+1)⟩
    obtain ⟨b, hb⟩ := ih y
    refine ⟨a + (p : ℤ_[p]) • b, ?_⟩
    rw [map_add, map_smul]
    change (f a).val (n+1) + (p : ℤ_[p]) • (f b).val (n+1) = x.val (n+1)
    rw [Nat.cast_smul_eq_nsmul, (f b).property.2 n, hb]
    change (f a).val (n+1) + (x.val (n+1) - (f a).val (n+1)) = x.val (n+1)
    rw [add_comm, sub_add_cancel]

theorem tower_fg (h : Finite (Set.range fun x : tower ℤ_[p] p M => x.val 1)) :
    Module.Finite ℤ_[p] (tower ℤ_[p] p M) := by
  classical
  let I := Set.range fun x : tower ℤ_[p] p M => x.val 1
  letI : Finite I := h
  letI : Fintype I := Fintype.ofFinite I
  choose v hv using fun i : I => i.property
  let b := Pi.basisFun ℤ_[p] I
  let f := b.constr ℤ_[p] v
  have first (x : tower ℤ_[p] p M) : ∃ c, (f c).val 1 = x.val 1 := by
    let i : I := ⟨x.val 1, x, rfl⟩
    refine ⟨b i, ?_⟩
    rw [show f (b i) = v i from b.constr_basis ℤ_[p] v i]
    exact hv i
  exact Module.Finite.of_surjective f (tower_surj f (tower_approx f first))

end Q473.ITateProd
