import s04_1080split_2_pair_a
import s04_1080split_2_pair_b
import s04_1080split_3_conditional

namespace Q473.D4Split
open Projection1080A X1080.Cartier Cotangent1080

variable {I : Type*} [Fintype I] {X : I → Type*} {Y H P : Type*}
    {G : I → Type*} [∀ i, CommGroup (G i)] [CommGroup H] [AddCommMonoid P]
    (R : ∀ i, X i → Submonoid (G i)) (W : Y → Submonoid H)
    (π : ∀ i, Dominant (R i) W) (ample : (Y → H) → Prop)
    (A : Geometry I (fun i => Additive (X i → G i)) P (Additive (Y → H)))
    (K : ∀ i, Additive (X i → G i))

/-- The identifications specify the local equations of the geometric pullbacks
and the meanings of effectiveness and bigness in the two input interfaces. -/
theorem canonical_big
    (eff : ∀ i E, A.effective i E → Effective (R i) E.toMul)
    (base : ∀ i E, (A.pull (A.projection i E)).toMul = pull (π i) E.toMul)
    (big : ∀ B, A.big B → Big W ample B.toMul)
    (gt : ∀ i, ∃ a e, A.ample i a ∧ A.effective i e ∧ K i = a + e)
    (finiteMap : A.genericallyFiniteOntoImage) :
    Big W ample (A.pull (∑ i, A.projection i (K i))).toMul := by
  obtain ⟨a,e,B,h,_,_,hb,eq⟩ := decompose A K gt finiteMap
  rw [eq]
  have toProduct (x y : Additive (Y → H)) : (x + y).toMul = x.toMul * y.toMul := rfl
  have aux (s : Finset I) :
      Big W ample (A.pull B + ∑ i ∈ s, A.pull (A.projection i (e i))).toMul := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using big _ hb
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm (A.pull (A.projection i (e i))), ← add_assoc,
        toProduct, base]
      exact big_add_pull (π i) ih (eff i _ (h i).2.1)
  exact aux Finset.univ

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The line of sections is indexed by the actual canonical product.
The external criterion is restricted to this source and this tensor degree. -/
theorem compose
    (eff : ∀ i E, A.effective i E → Effective (R i) E.toMul)
    (base : ∀ i E, (A.pull (A.projection i E)).toMul = pull (π i) E.toMul)
    (big : ∀ B, A.big B → Big W ample B.toMul)
    (gt : ∀ i, ∃ a e, A.ample i a ∧ A.effective i e ∧ K i = a + e)
    (finiteMap : A.genericallyFiniteOntoImage)
    (d : I → ℕ) (D : ∀ i, V →ₗ[k] (Fin (d i) → k))
    (rank : ∀ i, Function.Surjective (D i))
    (Sections : (Y → H) → Type*) (Cot : ℕ → Type*)
    (generalType : Prop)
    (schnell : ∀ L, Big W ample L → ∀ f : Sections L → Cot (∑ i, d i),
      Function.Injective f → generalType) :
    let L := (A.pull (∑ i, A.projection i (K i))).toMul
    Big W ample L ∧
      ∀ (coeff : Sections L → k), Function.Injective coeff →
      ∀ (f : Sections L → Cot (∑ i, d i))
        (evaluate : Cot (∑ i, d i) → (∀ i, Fin (d i) → V) → k),
        (∀ s u, evaluate (f s) u = coeff s * volume d D u) →
        Function.Injective f ∧ generalType := by
  have hb := canonical_big R W π ample A K eff base big gt finiteMap
  refine ⟨hb, ?_⟩
  intro coeff hcoeff f evaluate formula
  have inj := section_embedding d D rank coeff hcoeff f evaluate formula
  exact ⟨inj, schnell _ hb f inj⟩

end Q473.D4Split
