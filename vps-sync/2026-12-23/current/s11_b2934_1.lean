import Mathlib

namespace Q473.Incidence2934

variable {X : Type*} {e : ℕ}

/-- The fibre over a configuration consists of its marked points. -/
abbrev Config (X : Type*) (e : ℕ) := {s : Finset X // s.card = e}
abbrev Sheet (c : Config X e) := ↥c.val
abbrev Incidence (X : Type*) (e : ℕ) := Σ c : Config X e, Sheet c

def evaluation (z : Incidence X e) : X := z.2.val

noncomputable def ordering (c : Config X e) : Sheet c ≃ Fin e :=
  Fintype.equivFinOfCardEq (by simp [Sheet, c.property])

/-- Sections of the evaluation pullback over one finite fibre. -/
abbrev Push (L : X → Type*) (c : Config X e) :=
  (i : Sheet c) → L (evaluation (e := e) ⟨c,i⟩)

variable {L M : X → Type*} {c : Config X e}

def comparison (a : ∀ x, L x ≃ M x) : Push L c ≃ Push M c where
  toFun v i := a i.val (v i)
  invFun v i := (a i.val).symm (v i)
  left_inv v := by funext i; exact (a i.val).symm_apply_apply _
  right_inv v := by funext i; exact (a i.val).apply_symm_apply _

def orthogonal (q : ∀ x, L x → L x → ℤ) (u v : Push L c) : ℤ :=
  ∑ i : Sheet c, q i.val (u i) (v i)

theorem descent (q : ∀ x, L x → L x → ℤ) (u v : Push L c)
    (o : Sheet c ≃ Fin e) :
    orthogonal q u v =
      ∑ j : Fin e, q (o.symm j).val (u (o.symm j)) (v (o.symm j)) := by
  exact (Equiv.sum_comp o.symm (fun i : Sheet c => q i.val (u i) (v i))).symm

theorem compare_form (a : ∀ x, L x ≃ M x)
    (q : ∀ x, L x → L x → ℤ) (r : ∀ x, M x → M x → ℤ)
    (h : ∀ x u v, r x (a x u) (a x v) = q x u v) (u v : Push L c) :
    orthogonal r (comparison a u) (comparison a v) = orthogonal q u v := by
  apply Finset.sum_congr rfl
  intro i _
  exact h i.val (u i) (v i)

variable {d : Config X e}

def transport (p : Sheet d ≃ Sheet c)
    (t : ∀ j : Sheet d, L (p j).val ≃ L j.val) (v : Push L c) : Push L d :=
  fun j => t j (v (p j))

theorem naturality (p : Sheet d ≃ Sheet c) (a : ∀ x, L x ≃ M x)
    (t : ∀ j : Sheet d, L (p j).val ≃ L j.val)
    (s : ∀ j : Sheet d, M (p j).val ≃ M j.val)
    (h : ∀ j x, a j.val (t j x) = s j (a (p j).val x)) (v : Push L c) :
    comparison a (transport p t v) = transport p s (comparison a v) := by
  funext j
  exact h j (v (p j))

theorem isometry (p : Sheet d ≃ Sheet c)
    (t : ∀ j : Sheet d, L (p j).val ≃ L j.val)
    (q : ∀ x, L x → L x → ℤ)
    (h : ∀ j x y, q j.val (t j x) (t j y) = q (p j).val x y)
    (u v : Push L c) :
    orthogonal q (transport p t u) (transport p t v) = orthogonal q u v := by
  unfold orthogonal
  rw [← Equiv.sum_comp p (fun i : Sheet c => q i.val (u i) (v i))]
  apply Finset.sum_congr rfl
  intro j _
  exact h j (u (p j)) (v (p j))

end Q473.Incidence2934
