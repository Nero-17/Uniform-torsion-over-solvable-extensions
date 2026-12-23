import Q473.Variety.FieldStatements
import Q473.Main.Family
import Q473.Fields.Assembly

namespace Q473.LayerAdapter184
open Q473.Main Q473.Fields Q473.Variety

variable {g d : ℕ} (i : Member g d) (h p : ℕ)

abbrev Layer := ↥(i.variety.fieldTorsion (solvableLayer i.K h))

theorem layer_order (x : Layer i h) :
    addOrderOf x = addOrderOf x.val ∧ addOrderOf x ≠ 0 ∧ addOrderOf x.val ≠ 0 := by
  have he : addOrderOf x.val = addOrderOf x :=
    addOrderOf_injective (i.variety.fieldTorsion (solvableLayer i.K h)).subtype
      (fun _ _ hxy => Subtype.ext hxy) x
  obtain ⟨n, hn, hx⟩ : ∃ n : ℕ, 0 < n ∧ n • x.val = 0 := x.property
  have hp : 0 < addOrderOf x.val :=
    Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero hx) hn
  exact ⟨he.symm, he ▸ hp.ne', hp.ne'⟩

abbrev Killed := {x : Layer i h // ∃ n : ℕ, (∃ k : ℕ, n = p ^ k) ∧ n • x = 0}
abbrev Part := {x : Layer i h // ∃ k : ℕ, (p ^ k : ℕ) • x = 0}

def adapter : Killed i h p ≃ Part i h p where
  toFun x := ⟨x.val, by
    obtain ⟨n, ⟨k, rfl⟩, hx⟩ := x.property
    exact ⟨k, hx⟩⟩
  invFun y := ⟨y.val, by
    obtain ⟨k, hy⟩ := y.property
    exact ⟨p ^ k, ⟨k, rfl⟩, hy⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem forward (x : Killed i h p) :
    (adapter i h p x).val = x.val ∧ (adapter i h p x).val.val = x.val.val ∧
    addOrderOf (adapter i h p x).val = addOrderOf x.val ∧
    addOrderOf (adapter i h p x).val = addOrderOf x.val.val :=
  ⟨rfl, rfl, rfl, (layer_order i h x.val).1⟩

theorem backward (y : Part i h p) :
    ((adapter i h p).symm y).val = y.val ∧ ((adapter i h p).symm y).val.val = y.val.val ∧
    addOrderOf ((adapter i h p).symm y).val = addOrderOf y.val ∧
    addOrderOf ((adapter i h p).symm y).val = addOrderOf y.val.val :=
  ⟨rfl, rfl, rfl, (layer_order i h y.val).1⟩

end Q473.LayerAdapter184
