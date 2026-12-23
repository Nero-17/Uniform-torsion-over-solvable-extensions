import Mathlib

namespace Q473.Block2934
variable {I V : Type} [AddCommGroup V]

/-- After path transport the blocks are all identified with V.
The linear maps are indexed by target blocks. -/
def action (g : Equiv.Perm I × (I → V ≃+ V)) (x : I → V) (i : I) : V :=
  g.2 i (x (g.1.symm i))

theorem faithful [Nontrivial V] :
    Function.Injective (action (I := I) (V := V)) := by
  classical
  rintro ⟨s, A⟩ ⟨t, B⟩ he
  have h (x : I → V) (i : I) :
      A i (x (s.symm i)) = B i (x (t.symm i)) :=
    congrFun (congrFun he x) i
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hi (i : I) : s.symm i = t.symm i := by
    by_contra hn
    have e := h (fun j => if j = s.symm i then v else 0) i
    simp only [if_pos rfl, if_neg (Ne.symm hn), map_zero] at e
    exact hv ((A i).injective (e.trans (map_zero (A i)).symm))
  have hs : s = t := by
    ext i
    apply t.symm.injective
    rw [← hi (s i), s.symm_apply_apply, t.symm_apply_apply]
  have ha : A = B := by
    funext i
    ext w
    exact h (fun _ => w) i
  rw [hs, ha]

theorem zero_rank [Subsingleton V] (g h : Equiv.Perm I × (I → V ≃+ V)) :
    action g = action h := Subsingleton.elim _ _

theorem empty_config [IsEmpty I] :
    Function.Injective (action (I := I) (V := V)) := by
  intro g h _
  apply Prod.ext
  · ext i
    exact isEmptyElim i
  · funext i
    exact isEmptyElim i

end Q473.Block2934
