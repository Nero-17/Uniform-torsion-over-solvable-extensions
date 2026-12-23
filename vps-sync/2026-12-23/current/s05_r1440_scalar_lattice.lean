import Mathlib

namespace Q473.S05.Scalar1440

variable {V : Type*} [AddCommGroup V]

def factor (a c : ℤ) : ((V × V) × (V × V)) ≃+ ((V × V) × (V × V)) where
  toFun z := (z.1 + c • z.2, z.2 + a • (z.1 + c • z.2))
  invFun z := (z.1 - c • (z.2 - a • z.1), z.2 - a • z.1)
  left_inv := by intro z; simp
  right_inv := by intro z; simp
  map_add' := by
    intro x y
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, smul_add] <;> abel

theorem formula (a c : ℤ) (x y : V × V) :
    factor a c (x,y) = (x + c • y, a • x + (1 + a*c) • y) := by
  change (x + c • y, y + a • (x + c • y)) = _
  rw [smul_add, add_smul, one_smul, mul_smul]
  congr 1 <;> abel

def fourth (E : Submodule ℤ V) := (E.prod E).prod (E.prod E)

def stable (a c : ℤ) (L : Submodule ℤ ((V × V) × (V × V))) : Prop :=
  (∀ z ∈ L, factor a c z ∈ L) ∧ (∀ z ∈ L, (factor a c).symm z ∈ L)

theorem fourth_stable (a c : ℤ) (E : Submodule ℤ V) : stable a c (fourth E) := by
  let P := E.prod E
  constructor
  · intro z hz
    have hx : z.1 ∈ P := hz.1
    have hy : z.2 ∈ P := hz.2
    have hu := P.add_mem hx (P.smul_mem c hy)
    exact ⟨hu, P.add_mem hy (P.smul_mem a hu)⟩
  · intro z hz
    have hx : z.1 ∈ P := hz.1
    have hy : z.2 ∈ P := hz.2
    have hv := P.sub_mem hy (P.smul_mem a hx)
    exact ⟨P.sub_mem hx (P.smul_mem c hv), hv⟩

theorem lattice [Module ℚ V] (E : Submodule ℤ V) (S : Submodule ℚ V) (a c : ℤ) :
    stable a c (fourth E) ∧ stable a c (fourth (S.restrictScalars ℤ)) ∧
    stable a c (fourth E ⊓ fourth (S.restrictScalars ℤ)) := by
  have h := fourth_stable a c E
  have k := fourth_stable a c (S.restrictScalars ℤ)
  exact ⟨h, k, fun z hz => ⟨h.1 z hz.1, k.1 z hz.2⟩,
    fun z hz => ⟨h.2 z hz.1, k.2 z hz.2⟩⟩

end Q473.S05.Scalar1440
