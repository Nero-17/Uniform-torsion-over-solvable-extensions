import Mathlib

noncomputable section
namespace Q473.CE74.FilteredSections

variable {K : Type*} [Field K] {ι : Type*} {R : ι → Type*}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
  (I : ∀ i, Ideal (R i)) (matching : Submodule K (∀ i, R i))

def forget (j : ℕ) : (∀ i, ↥(I i ^ j)) →ₗ[K] (∀ i, R i) where
  toFun s i := (s i).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def twisted (j : ℕ) := matching.comap (forget (K := K) I j)

def embed (j : ℕ) : twisted I matching j →ₗ[K] matching where
  toFun s := ⟨forget (K := K) I j s.val, s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem embed_injective (j : ℕ) : Function.Injective (embed I matching j) := by
  intro s t h
  apply Subtype.ext
  funext i
  apply Subtype.ext
  exact congrFun (congrArg Subtype.val h) i

def adjacent (j : ℕ) : twisted I matching (j+1) →ₗ[K] twisted I matching j where
  toFun s := ⟨fun i => ⟨(s.val i).val,
    (show I i ^ (j+1) ≤ I i ^ j from Ideal.pow_le_pow_right (Nat.le_succ j))
      (s.val i).property⟩, s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem triangle (j : ℕ) :
    (embed I matching j).comp (adjacent I matching j) = embed I matching (j+1) := by
  apply LinearMap.ext
  intro s
  rfl

def vanishing (j : ℕ) : Submodule K matching where
  carrier := {s | ∀ i, s.val i ∈ I i ^ j}
  zero_mem' i := (I i ^ j).zero_mem
  add_mem' hs ht i := (I i ^ j).add_mem (hs i) (ht i)
  smul_mem' c _ hs i := ((I i ^ j).restrictScalars K).smul_mem c (hs i)

theorem image (j : ℕ) : LinearMap.range (embed I matching j) = vanishing I matching j := by
  apply le_antisymm
  · rintro _ ⟨s, rfl⟩ i
    exact (s.val i).property
  · intro s hs
    exact ⟨⟨fun i => ⟨s.val i, hs i⟩, s.property⟩, rfl⟩

theorem start : vanishing I matching 0 = ⊤ := by
  apply top_unique
  intro s _ i
  simp


variable {W : Type*} [AddCommGroup W] [Module K W]

/-- The two restriction maps include the transition functions on the overlaps. -/
def compatible (left right : (∀ i, R i) →ₗ[K] W) :=
  LinearMap.ker (left - right)

theorem compatible_iff (left right : (∀ i, R i) →ₗ[K] W) (s : ∀ i, R i) :
    s ∈ compatible left right ↔ left s = right s := by
  simp [compatible, sub_eq_zero]

theorem compatible_image (left right : (∀ i, R i) →ₗ[K] W) (j : ℕ)
    (s : compatible left right) :
    s ∈ LinearMap.range (embed I (compatible left right) j) ↔
      ∀ i, s.val i ∈ I i ^ j := by
  rw [image]
  rfl

theorem full_image (left right : (∀ i, R i) →ₗ[K] W) :
    LinearMap.range (embed I (compatible left right) 0) = ⊤ := by
  rw [image, start]

end Q473.CE74.FilteredSections
end
#print axioms Q473.CE74.FilteredSections.embed_injective
#print axioms Q473.CE74.FilteredSections.triangle
#print axioms Q473.CE74.FilteredSections.compatible_image
#print axioms Q473.CE74.FilteredSections.full_image
