import Q473Plus.Effect.GraphBasis
import Q473Plus.Effect.RootMarking
namespace Q473Plus.Effect.Atlas.Query
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {m N : ℕ} [NeZero N]

def standardPowers (ζ : k) (N : ℕ) (i j : Fin (m+m)) : k :=
  ζ ^ (symplecticEntry N i j).val

theorem primitive_character (ζ : k) (h : IsPrimitiveRoot ζ N) :
    ∃ χ : ZMod N → Ω, Function.Injective χ ∧ (∀ a, χ a ^ N = 1) ∧
      ∀ a, algebraMap k Ω (ζ ^ a.val) = χ a := by
  obtain ⟨e,he⟩ := RankTables.root_marking_of_primitive h
  let χ := fun a => algebraMap k Ω ((e a).toMul.val : k)
  refine ⟨χ,?_,?_,?_⟩
  · intro x y eq
    apply e.injective
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact (algebraMap k Ω).injective eq
  · intro a
    have hu : ((e a).toMul.val : k) ^ N = 1 := by
      simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg (fun u : kˣ => (u : k)) (e a).toMul.property
    unfold χ
    rw [← map_pow,hu,map_one]
  · intro a
    have ha : e a = a.val • e 1 := by
      rw [← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
    unfold χ
    rw [ha]
    change _ = algebraMap k Ω (((e 1).toMul ^ a.val).val : k)
    rw [Subgroup.coe_pow,Units.val_pow_eq_pow_val,he]

theorem standardPowers_spec (ζ : k) (h : IsPrimitiveRoot ζ N) (m : ℕ) :
    ∃ χ : ZMod N → Ω, Function.Injective χ ∧ (∀ a, χ a ^ N = 1) ∧
      ∀ i j : Fin (m+m), algebraMap k Ω (standardPowers ζ N i j) = χ (symplecticEntry N i j) := by
  obtain ⟨χ,inj,root,eq⟩ := primitive_character (Ω := Ω) ζ h
  exact ⟨χ,inj,root,fun i j => eq _⟩
end Q473Plus.Effect.Atlas.Query
