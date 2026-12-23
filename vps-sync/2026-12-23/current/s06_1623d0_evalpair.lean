import Mathlib

namespace Q473.EvalPair1623
variable {R : Type*} [Ring R] {e f h : R}

abbrev I (e : R) := {x : R // e * x = x}

theorem fixed_iff (he : e * e = e) (x : R) :
    e * x = x ↔ ∃ y, x = e * y := by
  constructor
  · exact fun hx => ⟨x, hx.symm⟩
  · rintro ⟨y, rfl⟩
    rw [← mul_assoc, he]

def act (x : I e) (r : R) : I e :=
  ⟨x.val * r, by rw [← mul_assoc, x.property]⟩

def plus (x y : I e) : I e :=
  ⟨x.val + y.val, by rw [mul_add, x.property, y.property]⟩

abbrev Hom (e f : R) := {g : I e → I f //
  (∀ x r, g (act x r) = act (g x) r) ∧
  (∀ x y, g (plus x y) = plus (g x) (g y))}

abbrev Corner (f e : R) := {a : R // f * a = a ∧ a * e = a}

theorem corner_iff (he : e * e = e) (hf : f * f = f) (a : R) :
    (f * a = a ∧ a * e = a) ↔ ∃ r, a = f * r * e := by
  constructor
  · rintro ⟨p,q⟩
    exact ⟨a, by rw [p,q]⟩
  · rintro ⟨r,rfl⟩
    constructor
    · rw [← mul_assoc, ← mul_assoc, hf]
    · rw [mul_assoc (f * r), he]

def left (a : Corner f e) : Hom e f :=
  ⟨fun x => ⟨a.val * x.val, by rw [← mul_assoc, a.property.1]⟩,
    fun x r => Subtype.ext (mul_assoc a.val x.val r).symm,
    fun x y => Subtype.ext (mul_add a.val x.val y.val)⟩

def ev (he : e * e = e) (g : Hom e f) : Corner f e := by
  let u : I e := ⟨e, he⟩
  refine ⟨(g.val u).val, (g.val u).property, ?_⟩
  have p : act u e = u := Subtype.ext he
  have q := g.property.1 u e
  rw [p] at q
  exact congrArg (fun z : I f => z.val) q.symm

theorem formula (he : e * e = e) (g : Hom e f) (x : I e) :
    (g.val x).val = (ev he g).val * x.val := by
  let u : I e := ⟨e, he⟩
  have p : act u x.val = x := Subtype.ext x.property
  have q := g.property.1 u x.val
  rw [p] at q
  exact congrArg (fun z : I f => z.val) q

def equiv (he : e * e = e) : Hom e f ≃ Corner f e where
  toFun := ev he
  invFun := left
  left_inv g := Subtype.ext (funext fun x => Subtype.ext (formula he g x).symm)
  right_inv a := Subtype.ext a.property.2

def comp (k : Hom f h) (g : Hom e f) : Hom e h :=
  ⟨fun x => k.val (g.val x), by
    constructor
    · intro x r
      change k.val (g.val (act x r)) = act (k.val (g.val x)) r
      rw [g.property.1, k.property.1]
    · intro x y
      change k.val (g.val (plus x y)) = plus (k.val (g.val x)) (k.val (g.val y))
      rw [g.property.2, k.property.2]⟩

theorem ev_comp (he : e * e = e) (hf : f * f = f) (k : Hom f h) (g : Hom e f) :
    (ev he (comp k g)).val = (ev hf k).val * (ev he g).val :=
  formula hf k (g.val ⟨e, he⟩)

def sumHom (g k : Hom e f) : Hom e f :=
  ⟨fun x => plus (g.val x) (k.val x), by
    constructor
    · intro x r
      change plus (g.val (act x r)) (k.val (act x r)) = act (plus (g.val x) (k.val x)) r
      rw [g.property.1, k.property.1]
      exact Subtype.ext (add_mul (g.val x).val (k.val x).val r).symm
    · intro x y
      change plus (g.val (plus x y)) (k.val (plus x y)) = plus (plus (g.val x) (k.val x)) (plus (g.val y) (k.val y))
      rw [g.property.2, k.property.2]
      exact Subtype.ext (add_add_add_comm (g.val x).val (g.val y).val
        (k.val x).val (k.val y).val)⟩

theorem ev_add (he : e * e = e) (g k : Hom e f) :
    (ev he (sumHom g k)).val = (ev he g).val + (ev he k).val := rfl

end Q473.EvalPair1623
