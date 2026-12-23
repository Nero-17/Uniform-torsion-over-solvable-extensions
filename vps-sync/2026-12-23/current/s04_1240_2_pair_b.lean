import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace Q473.CE74.Pair1240B

universe v u
variable {C : Type u} [Category.{v} C] [HasBinaryProducts C]
variable {X Y : C}

-- Structure of the represented group on test objects.
structure Law (X : C) where
  points : ∀ T : C, AddCommGroup (T ⟶ X)
  plus : X ⨯ X ⟶ X
  represents : ∀ (T : C) (a b : T ⟶ X),
    letI := points T
    prod.lift a b ≫ plus = a + b

def HomLaw (A : Law X) (B : Law Y) (f : X ⟶ Y) : Prop :=
  A.plus ≫ f = prod.map f f ≫ B.plus

theorem on_points (A : Law X) (B : Law Y) (f : X ⟶ Y)
    (hf : HomLaw A B f) (T : C) (a b : T ⟶ X) :
    letI := A.points T
    letI := B.points T
    (a + b) ≫ f = (a ≫ f) + (b ≫ f) := by
  letI := A.points T
  letI := B.points T
  change A.plus ≫ f = prod.map f f ≫ B.plus at hf
  change (a + b) ≫ f = (a ≫ f) + (b ≫ f)
  rw [← A.represents T a b, Category.assoc, hf, ← Category.assoc,
    ← B.represents T (a ≫ f) (b ≫ f)]
  congr 1
  ext <;> simp

def Kills (A : Law X) (B : Law Y) (m : X ⟶ X) (f : X ⟶ Y) : Prop :=
  ∀ (T : C) (a : T ⟶ X),
    letI := A.points T
    letI := B.points T
    a ≫ m = 0 → a ≫ f = 0

-- Equality on every cone over the kernel pair, in particular its projections.
theorem compatible (A : Law X) (B : Law Y) (m : X ⟶ X) (f : X ⟶ Y)
    (hm : HomLaw A A m) (hf : HomLaw A B f) (hk : Kills A B m f)
    (T : C) (a b : T ⟶ X) (h : a ≫ m = b ≫ m) : a ≫ f = b ≫ f := by
  letI := A.points T
  letI := B.points T
  have hz : (a - b) ≫ m = 0 := by
    suffices ((a - b) ≫ m) + (b ≫ m) = 0 + (b ≫ m) from add_right_cancel this
    rw [← on_points A A m hm T, sub_add_cancel, zero_add, h]
  have he := hk T (a - b) hz
  calc
    a ≫ f = ((a - b) + b) ≫ f := by rw [sub_add_cancel]
    _ = b ≫ f := by rw [on_points A B f hf T, he, zero_add]

theorem factor (A : Law X) (B : Law Y) (m : X ⟶ X) (f : X ⟶ Y)
    [EffectiveEpi m] [Epi (prod.map m m)]
    (hm : HomLaw A A m) (hf : HomLaw A B f) (hk : Kills A B m f) :
    ∃! g : X ⟶ Y, m ≫ g = f ∧ HomLaw A B g := by
  have hc : ∀ {T : C} (a b : T ⟶ X), a ≫ m = b ≫ m → a ≫ f = b ≫ f :=
    fun {T} => compatible A B m f hm hf hk T
  let g := EffectiveEpi.desc m f hc
  have hg : m ≫ g = f := EffectiveEpi.fac m f hc
  refine ⟨g, ⟨hg, ?_⟩, ?_⟩
  · unfold HomLaw at *
    apply (cancel_epi (prod.map m m)).mp
    have hp : prod.map m m ≫ prod.map g g = prod.map f f := by
      ext <;> simp [hg]
    rw [← Category.assoc, ← hm, Category.assoc, hg, hf]
    symm
    rw [← Category.assoc, hp]
  · intro g' h
    exact (cancel_epi m).mp (h.1.trans hg.symm)

theorem overlap {U : C} (m : U ⟶ U) [Epi m] (g h : U ⟶ Y)
    (f : U ⟶ Y) (hg : m ≫ g = f) (hh : m ≫ h = f) : g = h :=
  (cancel_epi m).mp (hg.trans hh.symm)

end Q473.CE74.Pair1240B
