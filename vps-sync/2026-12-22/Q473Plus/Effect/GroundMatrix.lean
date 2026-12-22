import Q473Plus.Effect.GroundDegree
noncomputable section
namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge
variable {K : Type} [Field K] {A X : AbelianVariety K}

def sliceEnd (v : GroundMap X A) (w : GroundMap A X) : groundOrder X →+ groundOrder A where
  toFun t := ⟨v.pts.comp (t.val.comp w.pts),by
    obtain ⟨u,h⟩ := t.property
    exact ⟨v.comp (u.comp w),by rw [← h]; rfl⟩⟩
  map_zero' := Subtype.ext (AddMonoidHom.ext fun _ => map_zero v.pts)
  map_add' t s := Subtype.ext (AddMonoidHom.ext fun x => map_add v.pts (t.val (w.pts x)) (s.val (w.pts x)))

variable (inc : Fin 4 → GroundMap A X) (proj : Fin 4 → GroundMap X A)
  (split : ∀ i j x, (proj i).pts ((inc j).pts x) = if i = j then x else 0)
  (total : ∀ x, ∑ i : Fin 4, (inc i).pts ((proj i).pts x) = x)

theorem apply_sum (f : Fin 4 → groundOrder X) (x : X.Points) :
    (∑ i, f i).val x = ∑ i, (f i).val x := by
  let φ : groundOrder X →+ X.Points :=
    ⟨⟨fun t => t.val x,rfl⟩,fun _ _ => rfl⟩
  exact map_sum φ f Finset.univ

def groundBlocks (split : ∀ i j x, (proj i).pts ((inc j).pts x) = if i = j then x else 0)
    (total : ∀ x, ∑ i : Fin 4, (inc i).pts ((proj i).pts x) = x) :
    groundOrder X →+* Matrix (Fin 4) (Fin 4) (groundOrder A) where
  toFun t := Matrix.of fun i j => sliceEnd (proj i) (inc j) t
  map_zero' := Matrix.ext fun i j => map_zero (sliceEnd (proj i) (inc j))
  map_add' t s := Matrix.ext fun i j => map_add (sliceEnd (proj i) (inc j)) t s
  map_one' := by
    apply Matrix.ext
    intro i j
    rw [Matrix.one_apply]
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change (proj i).pts ((inc j).pts x) = _
    rw [split]
    split <;> rfl
  map_mul' t s := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    erw [apply_sum]
    change (proj i).pts (t.val (s.val ((inc j).pts x))) = _
    conv_lhs => erw [← total (s.val ((inc j).pts x)),map_sum,map_sum]
    rfl

include split total in
theorem blocks_inj : Function.Injective (groundBlocks inc proj split total) := by
  intro t s h
  have same (i j : Fin 4) (x : A.Points) :
      (proj i).pts (t.val ((inc j).pts x)) = (proj i).pts (s.val ((inc j).pts x)) :=
    congrArg (fun M : Matrix (Fin 4) (Fin 4) (groundOrder A) => (M i j).val x) h
  have eq (j : Fin 4) (x : A.Points) : t.val ((inc j).pts x) = s.val ((inc j).pts x) := by
    exact (total _).symm.trans ((Finset.sum_congr rfl fun i _ => congrArg (inc i).pts (same i j x)).trans (total _))
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  erw [← total x,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => eq i _

include split total in
theorem blocks_surj : Function.Surjective (groundBlocks inc proj split total) := by
  intro M
  refine ⟨∑ i, ∑ j, sliceEnd (inc i) (proj j) (M i j),?_⟩
  apply Matrix.ext
  intro a b
  change sliceEnd (proj a) (inc b) _ = _
  rw [map_sum,Finset.sum_eq_single a]
  · rw [map_sum,Finset.sum_eq_single b]
    · apply Subtype.ext
      apply AddMonoidHom.ext
      intro x
      change (proj a).pts ((inc a).pts ((M a b).val ((proj b).pts ((inc b).pts x)))) = _
      simp [split]; rfl
    · intro j _ hj
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro x
      change (proj a).pts ((inc a).pts ((M a j).val ((proj j).pts ((inc b).pts x)))) = 0
      simp [split,hj]
    · simp
  · intro i _ hi
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change (proj a).pts ((inc i).pts ((M i j).val ((proj j).pts ((inc b).pts x)))) = 0
    simp [split,Ne.symm hi]
  · simp
end Q473Plus.Effect.RankTables
