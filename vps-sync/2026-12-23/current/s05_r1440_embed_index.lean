import s05_r1440_scaled_intersection
import s05_r1440_scaled_isometry

namespace Q473.CE74.EmbedIndex
open ScaledIntersection KernelPairB Q473.ScaledIsometry1440
noncomputable section

abbrev Four (V : Type*) := (V × V) × (V × V)

section
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
    (E : Submodule ℤ V) (S : Submodule ℚ V)

def emb : (O2 E S × O2 E S) →+ Four V where
  toFun := embed E S
  map_zero' := rfl
  map_add' _ _ := rfl

theorem inj : Function.Injective (emb E S) := by
  have h : Function.Injective (incl E) := by
    intro x y e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  intro x y e
  exact Prod.ext (Subtype.ext (h (congrArg Prod.fst e)))
    (Subtype.ext (h (congrArg Prod.snd e)))

def R : Submodule ℤ (Four V) :=
  ((E.prod E).prod (E.prod E)) ⊓
    ((S.prod S).prod (S.prod S)).toAddSubgroup.toIntSubmodule

theorem full_image :
    (⊤ : AddSubgroup (O2 E S × O2 E S)).map (emb E S) = (R E S).toAddSubgroup := by
  apply AddSubgroup.ext
  intro z
  constructor
  · rintro ⟨x, _, rfl⟩
    exact ⟨⟨⟨x.1.val.1.property, x.1.val.2.property⟩,
      ⟨x.2.val.1.property, x.2.val.2.property⟩⟩, ⟨x.1.property, x.2.property⟩⟩
  · intro hz
    change z ∈ (E.prod E).prod (E.prod E) ∧ z ∈ (S.prod S).prod (S.prod S) at hz
    let x : E × E := (⟨z.1.1, hz.1.1.1⟩, ⟨z.1.2, hz.1.1.2⟩)
    let y : E × E := (⟨z.2.1, hz.1.2.1⟩, ⟨z.2.2, hz.1.2.2⟩)
    exact ⟨(⟨x, hz.2.1⟩, ⟨y, hz.2.2⟩), trivial, rfl⟩

def act (p : ℕ) (ZV : (V × V) →ₗ[ℚ] (V × V)) :
    Four E →+ Four V where
  toFun := U E p ZV
  map_zero' := by simp [U]
  map_add' := by
    intro x y
    apply Prod.ext
    · simp [U, smul_add]
    · simp [U, smul_add] <;> abel

def A (p : ℕ) (ZV : (V × V) →ₗ[ℚ] (V × V)) : Submodule ℤ (Four V) :=
  ((act E p ZV).range ⊓ ((S.prod S).prod (S.prod S)).toAddSubgroup).toIntSubmodule

theorem transfer (p : ℕ) (hp : p.Prime)
    (Z : (E × E) →ₗ[ℤ] (E × E)) (ZV : (V × V) →ₗ[ℚ] (V × V))
    (agree : ∀ x, ZV (incl E x) = incl E (Z x)) :
    let M := (A E S p ZV).toAddSubgroup.map (nsmulAddMonoidHom (α := Four V) p)
    M ≤ (R E S).toAddSubgroup ∧
      M.relIndex (R E S).toAddSubgroup = (reduction (O2 E S) Z.toAddMonoidHom p).ker.index := by
  let K := (reduction (O2 E S) Z.toAddMonoidHom p).ker
  have hm : (A E S p ZV).toAddSubgroup.map (nsmulAddMonoidHom (α := Four V) p) =
      K.map (emb E S) := by
    have he := intersection E S p hp Z ZV agree
    simp only [Nat.cast_smul_eq_nsmul] at he
    exact SetLike.coe_injective he
  dsimp only
  rw [hm, ← full_image]
  constructor
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨x, trivial, rfl⟩
  · rw [AddSubgroup.relIndex_map_map_of_injective K ⊤ (inj E S)]
    simp [K]

end

theorem embed_index {V : Type*} [NormedAddCommGroup V] [Module ℚ V]
    (E : Submodule ℤ V) (S : Submodule ℚ V) (p : ℕ) (hp : p.Prime)
    (Z : (E × E) →ₗ[ℤ] (E × E)) (ZV : (V × V) →ₗ[ℚ] (V × V))
    (agree : ∀ x, ZV (incl E x) = incl E (Z x)) :
    scaled p (A E S p ZV) ≤ R E S ∧
      idx (scaled p (A E S p ZV)) (R E S) =
        (reduction (O2 E S) Z.toAddMonoidHom p).ker.index :=
  transfer E S p hp Z ZV agree

end
end Q473.CE74.EmbedIndex
