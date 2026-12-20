import Mathlib

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473.Variety.Law
variable {K : Type} [Field K] (X : Over (Spec (.of K)))

structure Operations where
  add : ∀ {T : Over (Spec (.of K))}, (T ⟶ X) → (T ⟶ X) → (T ⟶ X)
  neg : ∀ {T : Over (Spec (.of K))}, (T ⟶ X) → (T ⟶ X)
  zero : ∀ T : Over (Spec (.of K)), T ⟶ X
  add_nat : ∀ {S T : Over (Spec (.of K))} (u : S ⟶ T) (x y : T ⟶ X), u ≫ add x y = add (u ≫ x) (u ≫ y)
  neg_nat : ∀ {S T : Over (Spec (.of K))} (u : S ⟶ T) (x : T ⟶ X), u ≫ neg x = neg (u ≫ x)
  zero_nat : ∀ {S T : Over (Spec (.of K))} (u : S ⟶ T), u ≫ zero T = zero S

variable {X} (o : Operations X)

def FieldCheck : Prop :=
  ∀ (L : Type) [Field L] (s : Spec (.of L) ⟶ Spec (.of K)),
    ∃ (G : Type) (inst : AddCommGroup G) (f : (Over.mk s ⟶ X) → G),
      letI := inst
      Function.Injective f ∧ f (o.zero _) = 0 ∧
      (∀ x, f (o.neg x) = -f x) ∧ ∀ x y, f (o.add x y) = f x + f y

def Identities {T : Over (Spec (.of K))} (x y z : T ⟶ X) : Prop :=
  o.add (o.add x y) z = o.add x (o.add y z) ∧
  o.add (o.zero T) x = x ∧ o.add x (o.zero T) = x ∧
  o.add (o.neg x) x = o.zero T ∧ o.add x y = o.add y x

theorem field_identities (h : FieldCheck o) (L : Type) [Field L]
    (s : Spec (.of L) ⟶ Spec (.of K)) (x y z : Over.mk s ⟶ X) :
    Identities o x y z := by
  obtain ⟨G, inst, f, hf, h₀, hn, ha⟩ := h L s
  let _ : AddCommGroup G := inst
  unfold Identities
  refine ⟨hf ?_, hf ?_, hf ?_, hf ?_, hf ?_⟩ <;>
    simp only [ha, hn, h₀, add_assoc, add_zero, add_neg_cancel, add_comm, add_left_comm]

@[instance_reducible] def groupLaw (h : ∀ {T : Over (Spec (.of K))} (x y z : T ⟶ X), Identities o x y z)
    (T : Over (Spec (.of K))) : AddCommGroup (T ⟶ X) :=
  letI : Zero (T ⟶ X) := ⟨o.zero T⟩
  letI : Add (T ⟶ X) := ⟨o.add⟩
  letI : Neg (T ⟶ X) := ⟨o.neg⟩
  { add := o.add
    zero := o.zero T
    neg := o.neg
    add_assoc := fun x y z => (h x y z).1
    zero_add := fun x => (h x x x).2.1
    add_zero := fun x => (h x x x).2.2.1
    neg_add_cancel := fun x => (h x x x).2.2.2.1
    add_comm := fun x y => (h x y y).2.2.2.2
    nsmul := nsmulRec
    zsmul := zsmulRec }

end Q473.Variety.Law
