import Q473.Polar.Fourfold

namespace Q473.PolarBridge

open Q473.Polar

variable {E X : Type*} [AddCommGroup X] [AddCommGroup E]

def realImage (b : X →+ E) (L : AddSubgroup X) : Submodule ℤ E :=
  (L.map b).toIntSubmodule

theorem mem_realImage (b : X →+ E) (L : AddSubgroup X) (x : E) :
    x ∈ realImage b L ↔ ∃ y ∈ L, b y = x := Iff.rfl

def imageMap (b : X →+ E) (L : AddSubgroup X) : L →+ realImage b L where
  toFun y := ⟨b y.val, y.val, y.property, rfl⟩
  map_zero' := Subtype.ext (map_zero b)
  map_add' x y := Subtype.ext (map_add b x.val y.val)

noncomputable def imageEquiv (b : X →+ E) (L : AddSubgroup X)
    (hb : Set.InjOn b (L : Set X)) : L ≃+ realImage b L :=
  AddEquiv.ofBijective (imageMap b L) (by
    constructor
    · intro x y h
      exact Subtype.ext (hb x.property y.property (congrArg Subtype.val h))
    · rintro ⟨x, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩)

def multiples (p : ℕ) (L : AddSubgroup X) : AddSubgroup X :=
  L.map (nsmulAddMonoidHom (α := X) p)

theorem scale_realImage (b : X →+ E) (L : AddSubgroup X) (p : ℕ) (x : E) :
    x ∈ realImage b (multiples p L) ↔ ∃ y ∈ realImage b L, p • y = x := by
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨b y, ⟨y, hy, rfl⟩, (map_nsmul b p y).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨p • y, ⟨y, hy, rfl⟩, map_nsmul b p y⟩

theorem range_realImage {C : Type*} [AddCommGroup C] (b : X →+ E) (j : C →+ X) :
    (b.comp j).range = (realImage b j.range).toAddSubgroup := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨j a, ⟨a,rfl⟩,rfl⟩
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩

theorem pullback_realImage {C : Type*} [AddCommGroup C] (b : X →+ E) (j : C →+ X)
    (L : AddSubgroup X) (hl : L ≤ j.range) (hb : Set.InjOn b (j.range : Set X)) :
    (realImage b L).toAddSubgroup.comap (b.comp j) = L.comap j := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    have h : y = j x := hb (hl hy) ⟨x,rfl⟩ he
    change j x ∈ L
    exact h ▸ hy
  · intro hx
    exact ⟨j x,hx,rfl⟩

end Q473.PolarBridge
