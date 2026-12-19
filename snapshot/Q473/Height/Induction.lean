import Q473.Height.Slices
import Q473.Height.Counting

/-!
# Induction on fiber dimension and base dimension

The input is a geometric reduction for each family. Finite decompositions
and passage to a component parameter space are allowed before applying the
fiber-power argument. Only bounds for strictly smaller families are reused.
-/

namespace Q473.Height

universe u

/-- Rational parameters and the points to count over each parameter. -/
structure CountFamily where
  base : Type u
  points : base → Type u

namespace CountFamily

def Bounded (A : CountFamily) : Prop := ∃ N, ∀ b, PointBound (A.points b) N

def part (A : CountFamily) (P : ∀ b, A.points b → Prop) : CountFamily where
  base := A.base
  points b := {x : A.points b // P b x}

def onBase {X : ℕ → Type u} (T : SliceTower.{u,u} X) (Z : Set (X 0)) :
    CountFamily where
  base := {b : X 0 // b ∈ T.rational 0 ∧ b ∈ Z}
  points b := T.points b.val

def slices {X : ℕ → Type u} (T : SliceTower.{u,u} X) (n : ℕ)
    (Z : Set (X (n + 1))) : CountFamily where
  base := {x : X n // x ∈ T.rational n ∧ x ∉ wholeFiberLocus (T.forget n) Z}
  points x := {y : X (n + 1) // T.forget n y = x.val ∧ y ∈ T.rational (n + 1) ∧ y ∈ Z}

private theorem finite_bound (N : ℕ) : PointBound (Fin N) N := by
  intro k f hf
  simpa using Fintype.card_le_of_injective f hf

/-- A finite reduction records the actual maps between point sets. In
the component step only inhabited components need a parameter. -/
inductive Reduction (lower : CountFamily.{u} → Prop) : CountFamily.{u} → Prop where
  | smaller (A B : CountFamily.{u}) (hB : lower B)
      (maps : ∀ b, ∃ c, Nonempty (A.points b ↪ B.points c)) : Reduction lower A
  | finite (A : CountFamily.{u}) (N : ℕ)
      (maps : ∀ b, Nonempty (A.points b ↪ Fin N)) : Reduction lower A
  | split (A : CountFamily.{u}) (P : ∀ b, A.points b → Prop)
      (inside : Reduction lower (A.part P))
      (outside : Reduction lower (A.part (fun b x => ¬ P b x))) : Reduction lower A
  | components (A B : CountFamily.{u}) (N : ℕ) (π : ∀ b, A.points b → Fin N)
      (maps : ∀ b i, Nonempty {x : A.points b // π b x = i} →
        ∃ c, Nonempty ({x : A.points b // π b x = i} ↪ B.points c))
      (pieces : Reduction lower B) : Reduction lower A
  | tower {X : ℕ → Type u} [top : ∀ n, TopologicalSpace (X n)]
      (T : SliceTower.{u,u} X)
      (hopen : ∀ n, IsOpenMap (T.forget n))
      (hpower : ∃ n, ¬ Dense (T.rational n))
      (baseStep : ∀ Z : Set (X 0), IsClosed Z → (∃ b, b ∉ Z) →
        Reduction lower (onBase T Z))
      (fiberStep : ∀ n (Z : Set (X (n + 1))), IsClosed Z → (∃ y, y ∉ Z) →
        Reduction lower (slices T n Z)) :
      Reduction lower (onBase T Set.univ)

theorem Reduction.bounded {lower : CountFamily.{u} → Prop} {A : CountFamily.{u}}
    (h : Reduction lower A) (ih : ∀ B, lower B → B.Bounded) : A.Bounded := by
  induction h with
  | smaller A B hB maps =>
    obtain ⟨N, hN⟩ := ih B hB
    refine ⟨N, ?_⟩
    intro b
    obtain ⟨c, ⟨f⟩⟩ := maps b
    exact (hN c).of_injective f f.injective
  | finite A N maps =>
    refine ⟨N, ?_⟩
    intro b
    obtain ⟨f⟩ := maps b
    exact (finite_bound N).of_injective f f.injective
  | split A P _ _ left right =>
    obtain ⟨N, hN⟩ := left
    obtain ⟨M, hM⟩ := right
    exact ⟨N + M, fun b => PointBound.of_partition (P b) (hN b) (hM b)⟩
  | components A B N π maps _ pieces =>
    obtain ⟨M, hM⟩ := pieces
    refine ⟨N * M, ?_⟩
    intro b
    apply PointBound.of_fibres (π b) (finite_bound N)
    intro i
    by_cases hne : Nonempty {x : A.points b // π b x = i}
    · obtain ⟨c, ⟨f⟩⟩ := maps b i hne
      exact (hM c).of_injective f f.injective
    · intro k f _
      by_cases hk : 0 < k
      · exact (hne ⟨f ⟨0, hk⟩⟩).elim
      · exact (Nat.le_of_not_gt hk).trans (Nat.zero_le M)
  | @tower X top T hopen hpower _ _ baseStep fiberStep =>
    letI : ∀ n, TopologicalSpace (X n) := top
    have hbase : T.ProperBaseBounds := by
      intro Z hZ hproper
      obtain ⟨N, hN⟩ := baseStep Z hZ hproper
      refine ⟨N, ?_⟩
      rintro b hb hmem ⟨k, hk, f, hf⟩
      exact (not_le_of_gt hk) (hN ⟨b, hb, hmem⟩ k f hf)
    have hslices : T.ProperSliceBounds := by
      intro n Z hZ hproper
      obtain ⟨N, hN⟩ := fiberStep n Z hZ hproper
      refine ⟨N, ?_⟩
      intro x hx hmem k f hf hslice
      apply hN ⟨x, hx, hmem⟩ k (fun i => ⟨f i, hslice i⟩)
      intro i j hij
      exact hf (congrArg Subtype.val hij)
    obtain ⟨N, hN⟩ := T.uniformBound_of_not_dense hbase hslices hopen hpower
    exact ⟨N, fun b => hN b.val b.property.1⟩

variable {I : Type*} (families : I → CountFamily.{u}) (fiberDim baseDim : I → ℕ)

def LowerFamily (i : I) (B : CountFamily.{u}) : Prop :=
  ∃ j, (fiberDim j < fiberDim i ∨
    (fiberDim j = fiberDim i ∧ baseDim j < baseDim i)) ∧ B = families j

/-- Induct first on maximal fiber dimension and then on base dimension.
When the first dimension drops, the second dimension is unrestricted. -/
theorem bounded_by_dimensions
    (geometry : ∀ i, Reduction (LowerFamily families fiberDim baseDim i) (families i)) :
    ∀ i, (families i).Bounded := by
  suffices aux : ∀ d b : ℕ, ∀ i, fiberDim i = d → baseDim i = b →
      (families i).Bounded from fun i => aux _ _ i rfl rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d lowerFiber =>
    intro b
    induction b using Nat.strong_induction_on with
    | ind b lowerBase =>
      intro i hd hb
      apply (geometry i).bounded
      rintro B ⟨j, hdim, rfl⟩
      rcases hdim with h | ⟨heq, h⟩
      · exact lowerFiber _ (h.trans_eq hd) _ j rfl rfl
      · exact lowerBase _ (h.trans_eq hb) j (heq.trans hd) rfl

end CountFamily

/-- A reduction by dimension for each restriction-of-scalars family gives
a single bound over every extension in the specified degree range. -/
theorem bounded_degree_points_by_dimensions
    (G : Type*) [Group G] {Y : Type*} [MulAction G Y]
    {L : Type*} (embeddings : L → Type*) [∀ t, Fintype (embeddings t)]
    [∀ t, MulAction G (embeddings t)] (chosen : ∀ t, embeddings t)
    (transitive : ∀ t, ∀ i : embeddings t, ∃ g : G, g • chosen t = i)
    (degree : ℕ) {I : Type*} (families : I → CountFamily.{u})
    (fiberDim baseDim : I → ℕ)
    (geometry : ∀ i, CountFamily.Reduction
      (CountFamily.LowerFamily families fiberDim baseDim i) (families i))
    (parameters : ∀ e : Fin (degree + 1), 0 < e.val → ∃ i, ∀ t : L,
      Fintype.card (embeddings t) = e.val → ∃ b,
        Nonempty (↥(weilTuples G (embeddings t) Y) ↪ (families i).points b)) :
    ∃ bound : ℕ, ∀ t : L, Fintype.card (embeddings t) ≤ degree →
      PointBound ↥(stabilizerPoints G (embeddings t) Y (chosen t)) bound := by
  apply bounded_degree_points G embeddings chosen transitive degree
  intro e
  by_cases he : 0 < e.val
  · obtain ⟨i, hi⟩ := parameters e he
    obtain ⟨N, hN⟩ :=
      CountFamily.bounded_by_dimensions families fiberDim baseDim geometry i
    refine ⟨N, ?_⟩
    intro t ht
    obtain ⟨b, ⟨f⟩⟩ := hi t ht
    exact (hN b).of_injective f f.injective
  · refine ⟨0, ?_⟩
    intro t ht
    have hpos : 0 < Fintype.card (embeddings t) :=
      Fintype.card_pos_iff.mpr ⟨chosen t⟩
    exact (he (ht ▸ hpos)).elim

end Q473.Height
