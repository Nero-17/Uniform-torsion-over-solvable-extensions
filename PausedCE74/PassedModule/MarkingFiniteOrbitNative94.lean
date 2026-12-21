import MarkingMomentBoundNative94
import MarkingMomentRecoverNative93
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

variable [Fintype (V ≃ₗ[ZMod 3] W)]

abbrev momentIndex94 (P I : Type) [Fintype P] :=
  Σ n : Fin (Fintype.card P + 1), Fin n.val → I

noncomputable def finiteMoments94
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (p : V ≃ₗ[ZMod 3] W) (v : ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (j : momentIndex94 (V ≃ₗ[ZMod 3] W) (V ≃ₗ[ZMod 3] V)) : Ω :=
  markingMoments93 a p v (List.ofFn j.2)

theorem finite_recover94
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (shift : ∀ r u, a (markingRight90 r u) = shiftFree91 (a r) u)
    (p q : V ≃ₗ[ZMod 3] W) (v w : ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (eq : finiteMoments94 a p v = finiteMoments94 a q w) (r : V ≃ₗ[ZMod 3] W) :
    v.val (markingRelative93 p r) = w.val (markingRelative93 q r) := by
  have inj : Function.Injective (fun t => (a t).val) := by
    intro t s h
    let u := markingRelative93 t s
    have hs : markingRight90 t u = s := by
      ext x
      exact t.apply_symm_apply (s x)
    have hu : u = 1 := by
      apply (a t).property
      intro x
      change (shiftFree91 (a t) u).val x = (a t).val x
      rw [← shift,hs]
      exact (congrFun h x).symm
    rw [hu] at hs
    exact (marking_right_laws90 t 1 1).1.symm.trans hs
  apply sub_eq_zero.mp
  refine moment_bound94 (fun t => (a t).val) inj
    (fun t => v.val (markingRelative93 p t) - w.val (markingRelative93 q t)) ?_ r
  intro i hi
  simp only [mul_sub,Finset.sum_sub_distrib]
  have h := congrFun eq ⟨⟨i.length,Nat.lt_succ_of_le hi⟩,i.get⟩
  change markingMoments93 a p v (List.ofFn i.get) = markingMoments93 a q w (List.ofFn i.get) at h
  rw [List.ofFn_get] at h
  exact sub_eq_zero.mpr h

theorem finite_orbit94
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (shift : ∀ r u, a (markingRight90 r u) = shiftFree91 (a r) u)
    (p q : V ≃ₗ[ZMod 3] W) (v w : ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    : finiteMoments94 a p v = finiteMoments94 a q w ↔
      ∃ u, markingRight90 p u = q ∧ shiftFree91 v u = w := by
  constructor
  · intro eq
    let u := markingRelative93 p q
    have hq : markingRight90 p u = q := by
      ext x
      exact p.apply_symm_apply (q x)
    refine ⟨u,hq,Subtype.ext ?_⟩
    funext x
    have hx := finite_recover94 a shift p q v w eq (markingRight90 q x)
    have right : markingRelative93 q (markingRight90 q x) = x := by
      ext y
      exact q.symm_apply_apply (x y)
    have left : markingRelative93 p (markingRight90 q x) = u * x := by
      ext y
      rfl
    rw [right,left] at hx
    exact hx
  · rintro ⟨u,rfl,rfl⟩
    funext j
    exact congrFun (marking_weighted_diag93
      (fun r (i : List (V ≃ₗ[ZMod 3] V)) => (i.map (a r).val).prod) p u v).symm (List.ofFn j.2)

#print axioms finite_orbit94
end Q473Plus.Lie.Grid.Model
