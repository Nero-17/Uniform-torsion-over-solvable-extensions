import Mathlib.Data.Part
import Mathlib.Data.Set.Basic

namespace Q473.CE74.R1021

variable {S I O : Type*}

/-- A finite list records exactly the successive states after the initial one. -/
def Valid (step : S → Option S) : S → List S → S → Prop
  | s, [], t => s = t
  | s, u :: us, t => step s = some u ∧ Valid step u us t

theorem terminal_unique (step : S → Option S) {s t u : S} {xs ys : List S}
    (hx : Valid step s xs t) (hy : Valid step s ys u)
    (ht : step t = none) (hu : step u = none) : t = u := by
  induction xs generalizing s ys with
  | nil =>
    change s = t at hx
    subst s
    cases ys with
    | nil => exact hy
    | cons y ys =>
      have h : step t = some y := (show step t = some y ∧ Valid step y ys u from hy).1
      rw [ht] at h
      cases h
  | cons x xs ih =>
    change step s = some x ∧ Valid step x xs t at hx
    cases ys with
    | nil =>
      change s = u at hy
      subst s
      have h := hx.1
      rw [hu] at h
      cases h
    | cons y ys =>
      change step s = some y ∧ Valid step y ys u at hy
      have e : x = y := Option.some.inj (hx.1.symm.trans hy.1)
      subst y
      exact ih hx.2 hy.2

def Accepted (step : S → Option S) (init : I → S) (decode : S → Option O)
    (i : I) (xs : List S) (t : S) (o : O) : Prop :=
  Valid step (init i) xs t ∧ step t = none ∧ decode t = some o

/-- The input contains the field, target and threshold. The output is the
whole exceptional-set code, before any geometric interpretation. -/
theorem accepted_exact (step : S → Option S) (init : I → S) (decode : S → Option O)
    (solver : I → Part O) (i : I) (domain : (solver i).Dom)
    (correct : ∃ ys u, Accepted step init decode i ys u ((solver i).get domain))
    {xs : List S} {t : S} {o : O} (h : Accepted step init decode i xs t o) :
    o = (solver i).get domain := by
  obtain ⟨ys,u,hy,hu,hout⟩ := correct
  obtain ⟨hx,ht,ho⟩ := h
  have e := terminal_unique step hx hy ht hu
  subst t
  exact Option.some.inj (ho.symm.trans hout)

theorem checked_outside (step : S → Option S) (init : I → S) (decode : S → Option O)
    (solver : I → Part O) (i : I) (domain : (solver i).Dom)
    (correct : ∃ ys u, Accepted step init decode i ys u ((solver i).get domain))
    {xs : List S} {t : S} {o : O} (h : Accepted step init decode i xs t o)
    {Point : Type*} (exceptional : I → O → Set Point) (p : Point)
    (outside : p ∉ exceptional i o) : p ∉ exceptional i ((solver i).get domain) := by
  rw [← accepted_exact step init decode solver i domain correct h]
  exact outside

end Q473.CE74.R1021
