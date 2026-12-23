import Mathlib

namespace Q473.CE74.QuotientD3

/-- W fixes the prime, both lattices, the action, the word and all depths.
Each predicate is the full statement at that witness, including its quantifiers.
The edge functions are supplied by the original proofs, independently of
the seven external facts used at a particular witness. -/
structure Diagram (W : Type*) where
  s03_488 : W → Prop
  s03_498a_conditional : W → Prop
  s03_507_conditional : W → Prop
  s03_516_conditional : W → Prop
  s03_537_conditional : W → Prop
  s03_537a_conditional : W → Prop
  s03_x468 : W → Prop
  s03_498a : W → Prop
  s03_516 : W → Prop
  s03_498 : W → Prop
  s03_537a : W → Prop
  s03_507 : W → Prop
  s03_528 : W → Prop
  s03_537 : W → Prop
  s03_558 : W → Prop
  edge498a : ∀ w, s03_488 w → s03_498a_conditional w → s03_498a w
  edge516 : ∀ w, s03_488 w → s03_516_conditional w → s03_516 w
  edge498 : ∀ w, s03_498a w → s03_498 w
  edge537a : ∀ w, s03_516 w → s03_537a_conditional w → s03_537a w
  edge507 : ∀ w, s03_498 w → s03_x468 w → s03_507_conditional w → s03_507 w
  edge528 : ∀ w, s03_507 w → s03_516 w → s03_528 w
  edge537 : ∀ w, s03_528 w → s03_537a w → s03_537_conditional w → s03_537 w
  edge558 : ∀ w, s03_537 w → s03_x468 w → s03_558 w

variable {W : Type*} (D : Diagram W) (w : W)

theorem s03_498a (h488 : D.s03_488 w) (h498a_conditional : D.s03_498a_conditional w) :
    D.s03_498a w :=
  D.edge498a w h488 h498a_conditional

theorem s03_516 (h488 : D.s03_488 w) (h516_conditional : D.s03_516_conditional w) :
    D.s03_516 w :=
  D.edge516 w h488 h516_conditional

theorem s03_498 (h488 : D.s03_488 w) (h498a_conditional : D.s03_498a_conditional w) :
    D.s03_498 w :=
  D.edge498 w (s03_498a D w h488 h498a_conditional)

theorem s03_537a (h488 : D.s03_488 w) (h516_conditional : D.s03_516_conditional w) (h537a_conditional : D.s03_537a_conditional w) :
    D.s03_537a w :=
  D.edge537a w (s03_516 D w h488 h516_conditional) h537a_conditional

theorem s03_507 (h488 : D.s03_488 w) (h498a_conditional : D.s03_498a_conditional w) (h507_conditional : D.s03_507_conditional w) (hx468 : D.s03_x468 w) :
    D.s03_507 w :=
  D.edge507 w (s03_498 D w h488 h498a_conditional) hx468 h507_conditional

theorem s03_528 (h488 : D.s03_488 w) (h498a_conditional : D.s03_498a_conditional w) (h507_conditional : D.s03_507_conditional w) (h516_conditional : D.s03_516_conditional w) (hx468 : D.s03_x468 w) :
    D.s03_528 w :=
  D.edge528 w (s03_507 D w h488 h498a_conditional h507_conditional hx468) (s03_516 D w h488 h516_conditional)

theorem s03_537 (h488 : D.s03_488 w) (h498a_conditional : D.s03_498a_conditional w) (h507_conditional : D.s03_507_conditional w) (h516_conditional : D.s03_516_conditional w) (h537_conditional : D.s03_537_conditional w) (h537a_conditional : D.s03_537a_conditional w) (hx468 : D.s03_x468 w) :
    D.s03_537 w :=
  D.edge537 w (s03_528 D w h488 h498a_conditional h507_conditional h516_conditional hx468) (s03_537a D w h488 h516_conditional h537a_conditional) h537_conditional

theorem s03_558 (h488 : D.s03_488 w) (h498a_conditional : D.s03_498a_conditional w) (h507_conditional : D.s03_507_conditional w) (h516_conditional : D.s03_516_conditional w) (h537_conditional : D.s03_537_conditional w) (h537a_conditional : D.s03_537a_conditional w) (hx468 : D.s03_x468 w) :
    D.s03_558 w :=
  D.edge558 w (s03_537 D w h488 h498a_conditional h507_conditional h516_conditional h537_conditional h537a_conditional hx468) hx468

theorem compose_d3_quotient (h488 : D.s03_488 w) (h498a_conditional : D.s03_498a_conditional w) (h507_conditional : D.s03_507_conditional w) (h516_conditional : D.s03_516_conditional w) (h537_conditional : D.s03_537_conditional w) (h537a_conditional : D.s03_537a_conditional w) (hx468 : D.s03_x468 w) :
    D.s03_498a w ∧
    D.s03_516 w ∧
    D.s03_498 w ∧
    D.s03_537a w ∧
    D.s03_507 w ∧
    D.s03_528 w ∧
    D.s03_537 w ∧
    D.s03_558 w :=
  ⟨s03_498a D w h488 h498a_conditional,
   s03_516 D w h488 h516_conditional,
   s03_498 D w h488 h498a_conditional,
   s03_537a D w h488 h516_conditional h537a_conditional,
   s03_507 D w h488 h498a_conditional h507_conditional hx468,
   s03_528 D w h488 h498a_conditional h507_conditional h516_conditional hx468,
   s03_537 D w h488 h498a_conditional h507_conditional h516_conditional h537_conditional h537a_conditional hx468,
   s03_558 D w h488 h498a_conditional h507_conditional h516_conditional h537_conditional h537a_conditional hx468⟩

/-- The two lengths use the same index and the same codimension, including
the case where the extra column kills the common-entry relation. -/
theorem lengths (n t s a r h d e w : ℕ) (hn : 3 ≤ n) (hodd : Odd n)
    (ht : t = r * 2 ^ h) (hs : t = a * n + s)
    (hr : 30 * n ≤ r) (hd : d = t + t)
    (he : e + (2 * n - 2) = d + (if s ≤ (n + 1) / 2 - 1 then 0 else 1))
    (hw : w = if 2 * s < n then 0 else 1) :
    d = 2 * (r * 2 ^ h) ∧ e = 2 * t - 2 * n + 2 + w := by
  obtain ⟨k, hk⟩ := hodd
  have hrt : r ≤ t := by
    rw [ht]
    exact Nat.le_mul_of_pos_right r (by positivity)
  have hbit : s ≤ (n + 1) / 2 - 1 ↔ 2 * s < n := by omega
  simp only [hbit, ← hw] at he
  omega

end Q473.CE74.QuotientD3
