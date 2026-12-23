import Mathlib

open CategoryTheory CategoryTheory.Limits
namespace Q473.Shear1152
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] {X P : C}

def add (m : X ⨯ X ⟶ X) {T : C} (x y : T ⟶ X) : T ⟶ X :=
  prod.lift x y ≫ m

def shear (m : X ⨯ X ⟶ X) : X ⨯ X ⟶ X ⨯ X :=
  prod.lift prod.fst m

lemma shear_points (m : X ⨯ X ⟶ X) (z : P ⟶ X)
    (assoc : ∀ x y w : P ⟶ X, add m (add m x y) w = add m x (add m y w))
    (comm : ∀ x y : P ⟶ X, add m x y = add m y x)
    (unit : ∀ x : P ⟶ X, add m z x = x)
    (neg : ∀ x : P ⟶ X, ∃ y, add m x y = z) :
    Function.Bijective (fun a : P ⟶ X ⨯ X => a ≫ shear m) := by
  have cancel (x y w : P ⟶ X) (h : add m x y = add m x w) : y = w := by
    obtain ⟨t, ht⟩ := neg x
    have e := congrArg (add m t) h
    rw [← assoc, ← assoc, comm t x, ht, unit, unit] at e
    exact e
  constructor
  · intro a b h
    have hf : a ≫ prod.fst = b ≫ prod.fst := by
      simpa [shear] using congrArg (fun l : P ⟶ X ⨯ X => l ≫ prod.fst) h
    have hs : a ≫ m = b ≫ m := by
      simpa [shear] using congrArg (fun l : P ⟶ X ⨯ X => l ≫ prod.snd) h
    apply prod.hom_ext hf
    apply cancel (a ≫ prod.fst)
    conv_rhs => rw [hf]
    unfold add
    rw [← prod.comp_lift, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id, Category.comp_id, hs]
  · intro b
    obtain ⟨t, ht⟩ := neg (b ≫ prod.fst)
    refine ⟨prod.lift (b ≫ prod.fst) (add m t (b ≫ prod.snd)), ?_⟩
    apply prod.hom_ext
    · simp [shear]
    · rw [Category.assoc]
      simp only [shear, prod.lift_snd]
      change add m (b ≫ prod.fst) (add m t (b ≫ prod.snd)) = _
      rw [← assoc, ht, unit]

/-- Here C is the category over the base field. Point detection is the
reduced-source, separated-target test, and the projection criterion is
applied to the same smooth proper square in characteristic zero. -/
theorem regular_inverse (m : X ⨯ X ⟶ X)
    (zero : ∀ T : C, T ⟶ X) (natural : ∀ {T U : C} (a : T ⟶ U), a ≫ zero U = zero T)
    (detect : ∀ (a b : X ⟶ X), (∀ t : P ⟶ X, t ≫ a = t ≫ b) → a = b)
    (proper : (X ⨯ X ⟶ X ⨯ X) → Prop)
    (properSquare : ∀ f, proper f)
    (criterion : ∀ f, proper f → Function.Bijective (fun a : P ⟶ X ⨯ X => a ≫ f) → IsIso f)
    (assoc : ∀ x y w : P ⟶ X, add m (add m x y) w = add m x (add m y w))
    (comm : ∀ x y : P ⟶ X, add m x y = add m y x)
    (unit : ∀ x : P ⟶ X, add m (zero P) x = x)
    (neg : ∀ x : P ⟶ X, ∃ y, add m x y = zero P) :
    IsIso (shear m) ∧
    (∀ x y : X ⟶ X, add m x y = add m y x) ∧
    (∀ x : X ⟶ X, add m (zero X) x = x) ∧
    (∃ i : X ⟶ X, add m (𝟙 X) i = zero X ∧ add m i (𝟙 X) = zero X) := by
  haveI h := criterion (shear m) (properSquare _) (shear_points m (zero P) assoc comm unit neg)
  have hc (x y : X ⟶ X) : add m x y = add m y x := by
    apply detect
    intro t
    simp only [add, ← Category.assoc, prod.comp_lift]
    exact comm (t ≫ x) (t ≫ y)
  refine ⟨h, hc, ?_, ?_⟩
  · intro x
    apply detect
    intro t
    rw [add, ← Category.assoc, prod.comp_lift, natural]
    exact unit (t ≫ x)
  · let w := prod.lift (𝟙 X) (zero X) ≫ inv (shear m)
    have hw : w ≫ shear m = prod.lift (𝟙 X) (zero X) := by simp [w]
    have hf : w ≫ prod.fst = 𝟙 X := by
      simpa [shear] using congrArg (fun l : X ⟶ X ⨯ X => l ≫ prod.fst) hw
    have hs : w ≫ m = zero X := by
      simpa [shear] using congrArg (fun l : X ⟶ X ⨯ X => l ≫ prod.snd) hw
    have hi : add m (𝟙 X) (w ≫ prod.snd) = zero X := by
      unfold add
      rw [← hf, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id, hs]
    exact ⟨w ≫ prod.snd, hi, (hc _ _).trans hi⟩

/-- The graph supplies the operation via the inverse of its first two projections. -/
theorem inverse_from_graph {G : C} (π : G ≅ X ⨯ X) (third : G ⟶ X)
    (zero : ∀ T : C, T ⟶ X) (natural : ∀ {T U : C} (a : T ⟶ U), a ≫ zero U = zero T)
    (detect : ∀ (a b : X ⟶ X), (∀ t : P ⟶ X, t ≫ a = t ≫ b) → a = b)
    (proper : (X ⨯ X ⟶ X ⨯ X) → Prop)
    (properSquare : ∀ f, proper f)
    (criterion : ∀ f, proper f → Function.Bijective (fun a : P ⟶ X ⨯ X => a ≫ f) → IsIso f)
    (assoc : ∀ x y w : P ⟶ X, add (π.inv ≫ third) (add (π.inv ≫ third) x y) w =
      add (π.inv ≫ third) x (add (π.inv ≫ third) y w))
    (comm : ∀ x y : P ⟶ X, add (π.inv ≫ third) x y = add (π.inv ≫ third) y x)
    (unit : ∀ x : P ⟶ X, add (π.inv ≫ third) (zero P) x = x)
    (neg : ∀ x : P ⟶ X, ∃ y, add (π.inv ≫ third) x y = zero P) :
    π.hom ≫ (π.inv ≫ third) = third ∧
    IsIso (shear (π.inv ≫ third)) ∧
    (∀ x y : X ⟶ X, add (π.inv ≫ third) x y = add (π.inv ≫ third) y x) ∧
    (∀ x : X ⟶ X, add (π.inv ≫ third) (zero X) x = x) ∧
    (∃ i : X ⟶ X, add (π.inv ≫ third) (𝟙 X) i = zero X ∧
      add (π.inv ≫ third) i (𝟙 X) = zero X) := by
  exact ⟨by simp, regular_inverse (π.inv ≫ third) zero natural detect proper
    properSquare criterion assoc comm unit neg⟩

theorem lift_assoc {T : C} (m : X ⨯ X ⟶ X)
    (detect : ∀ a b : T ⟶ X, (∀ t : P ⟶ T, t ≫ a = t ≫ b) → a = b)
    (assoc : ∀ x y w : P ⟶ X, add m (add m x y) w = add m x (add m y w))
    (a b c : T ⟶ X) : add m (add m a b) c = add m a (add m b c) := by
  apply detect
  intro t
  simp only [add, ← Category.assoc, prod.comp_lift]
  exact assoc (t ≫ a) (t ≫ b) (t ≫ c)

end
end Q473.Shear1152