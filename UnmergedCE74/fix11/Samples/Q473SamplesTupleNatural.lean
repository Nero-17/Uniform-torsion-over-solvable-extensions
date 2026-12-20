import Q473Plus.Effect.FibreTower

namespace Q473Plus.Effect.Payload.GeometricFamily.Tower
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K : Type} [Field K] {F : GeometricFamily K} (T : Tower F)
    {b : Spec (CommRingCat.of K) ⟶ F.B} {k r : ℕ}
    (points : Fin k ↪ F.points b) (e : Fin r ↪ Fin k)

abbrev sampleTupleAt (b : Spec (CommRingCat.of K) ⟶ F.B) :=
  Σ n : ℕ, {z : Spec (CommRingCat.of K) ⟶ T.W n // z ≫ T.q n = b}

def sampleTuplePush (y : F.points b) (p : T.sampleTupleAt b) : T.sampleTupleAt b :=
  ⟨p.1 + 1, (T.cart p.1).lift p.2.val y.val (p.2.property.trans y.property.1.symm), by
    erw [← T.comp p.1, ← Category.assoc, IsPullback.lift_fst, p.2.property]⟩

def sampleTuplePack (xs : List ℕ) (hx : ∀ x ∈ xs, x < k) : T.sampleTupleAt b :=
  ⟨xs.length, T.tuple points xs hx⟩

theorem sampleTuplePack_cons (xs : List ℕ) (x : ℕ) (hx : ∀ a ∈ x :: xs, a < k) :
    T.sampleTuplePack points (x :: xs) hx =
      T.sampleTuplePush (points ⟨x, hx x (List.mem_cons_self ..)⟩)
        (T.sampleTuplePack points xs (fun a ha => hx a (List.mem_cons_of_mem _ ha))) := by
  unfold sampleTuplePack
  rw [tuple]
  rfl

theorem sampleTuple_subembedding (xs : List (Fin r))
    (hx : ∀ x ∈ xs.map Fin.val, x < r)
    (hy : ∀ x ∈ xs.map (fun j => (e j).val), x < k) :
    T.sampleTuplePack (e.trans points) (xs.map Fin.val) hx =
      T.sampleTuplePack points (xs.map (fun j => (e j).val)) hy := by
  induction xs with
  | nil =>
    change T.sampleTuplePack (e.trans points) [] hx = T.sampleTuplePack points [] hy
    unfold sampleTuplePack
    rw [tuple, tuple]
  | cons x xs ih =>
    simp only [List.map_cons] at hx hy ⊢
    rw [sampleTuplePack_cons, sampleTuplePack_cons]
    exact congrArg (T.sampleTuplePush (points (e x)))
      (ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
          (fun a ha => hy a (List.mem_cons_of_mem _ ha)))

theorem good_subembedding (V : ∀ i, Set ↥(T.W i)) (xs : List (Fin r)) :
    T.good V (e.trans points) (xs.map Fin.val) ↔
      T.good V points (xs.map (fun j => (e j).val)) := by
  have hx : ∀ x ∈ xs.map Fin.val, x < r := by
    intro x h
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    exact j.isLt
  have hy : ∀ x ∈ xs.map (fun j => (e j).val), x < k := by
    intro x h
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    exact (e j).isLt
  let hit : T.sampleTupleAt b → Prop := fun p =>
    p.2.val (IsLocalRing.closedPoint K) ∈ V p.1
  have eq := congrArg hit (T.sampleTuple_subembedding points e xs hx hy)
  constructor
  · rintro ⟨_, h⟩
    exact ⟨hy, Eq.mp eq h⟩
  · rintro ⟨_, h⟩
    exact ⟨hx, Eq.mpr eq h⟩

#print axioms good_subembedding
end
end Q473Plus.Effect.Payload.GeometricFamily.Tower



