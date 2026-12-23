import HilbertMultiplication
import s04_1240_1_group_identities_local

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Q473Plus.Effect.Payload.HilbertGroup
noncomputable section
namespace Q473.LocalLaws1240.Torsion

variable {A S T : Scheme.{0}} {p : A ⟶ S} (G : Ops p) {t : T ⟶ S}

def timesPt (x : Pt p t) (n : ℕ) : Pt p t :=
  multiple G.M G.hM G.e G.he x n

theorem times_zero (x : Pt p t) : timesPt G x 0 = unitPt G t := by
  unfold timesPt
  simp only [multiple]
  all_goals rfl

theorem times_succ (x : Pt p t) (n : ℕ) :
    timesPt G x (n+1) = mul G (timesPt G x n) x := by
  unfold timesPt
  simp only [multiple]
  all_goals rfl

variable (N : ℕ)

abbrev m : A ⟶ A := (multiplication G.M G.hM G.e G.he (2*N)).val

theorem eval (x : Pt p t) :
    x.val ≫ m G N = (timesPt G x (2*N)).val :=
  multiplication_apply G.M G.hM G.e G.he (2*N) x

abbrev killed (t : T ⟶ S) := {x : Pt p t // timesPt G x (2*N) = unitPt G t}
abbrev fiber (t : T ⟶ S) := Pt (pullback.snd (m G N) G.e) t

def liftPt (x : killed G N t) : fiber G N t :=
  ⟨pullback.lift x.val.val t ((eval G N x.val).trans (congrArg Subtype.val x.property)),
    pullback.lift_snd _ _ _⟩

theorem first (x : killed G N t) :
    (liftPt G N x).val ≫ pullback.fst (m G N) G.e = x.val.val :=
  pullback.lift_fst _ _ _

theorem square (y : fiber G N t) :
    (y.val ≫ pullback.fst (m G N) G.e) ≫ m G N = t ≫ G.e := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, y.property]

def projectPt (y : fiber G N t) : Pt p t :=
  ⟨y.val ≫ pullback.fst (m G N) G.e, by
    have hm : m G N ≫ p = p := (multiplication G.M G.hM G.e G.he (2*N)).property
    have h := congrArg (fun u : T ⟶ A => u ≫ p) (square G N y)
    simpa only [Category.assoc, hm, G.he, Category.comp_id] using h⟩

def projectKilled (y : fiber G N t) : killed G N t :=
  ⟨projectPt G N y, Subtype.ext ((eval G N (projectPt G N y)).symm.trans (square G N y))⟩

def equiv (t : T ⟶ S) : killed G N t ≃ fiber G N t where
  toFun := liftPt G N
  invFun := projectKilled G N
  left_inv x := Subtype.ext (Subtype.ext (first G N x))
  right_inv y := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact first G N (projectKilled G N y)
    · exact (liftPt G N (projectKilled G N y)).property.trans y.property.symm

theorem equiv_fst (x : killed G N t) :
    (equiv G N t x).val ≫ pullback.fst (m G N) G.e = x.val.val :=
  first G N x

end Q473.LocalLaws1240.Torsion
