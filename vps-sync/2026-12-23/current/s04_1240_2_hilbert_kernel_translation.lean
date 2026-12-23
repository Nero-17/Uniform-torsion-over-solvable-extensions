import HilbertMultiplication
import s04_1240_1_group_identities_local

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473.LocalLaws1240.Translation
noncomputable section
variable {A S T U : Scheme.{0}} {p : A ⟶ S} (G : Ops p)
  {s : T ⟶ S} {r : U ⟶ S}

abbrev times (n : ℕ) (x : Pt p s) : Pt p s :=
  Q473Plus.Effect.Payload.HilbertGroup.multiple G.M G.hM G.e G.he x n

abbrev mMap (n : ℕ) : A ⟶ A :=
  (Q473Plus.Effect.Payload.HilbertGroup.multiplication G.M G.hM G.e G.he n).val

theorem evalM (n : ℕ) (x : Pt p s) : x.val ≫ mMap G n = (times G n x).val :=
  Q473Plus.Effect.Payload.HilbertGroup.multiplication_apply G.M G.hM G.e G.he n x

theorem additive (h : Laws G s) (x y : Pt p s) (n : ℕ) :
    times G n (mul G x y) = mul G (times G n x) (times G n y) := by
  induction n with
  | zero => exact (h.left_unit (unitPt G s)).symm
  | succ n ih =>
    change mul G (times G n (mul G x y)) (mul G x y) =
      mul G (mul G (times G n x) x) (mul G (times G n y) y)
    rw [ih, h.assoc, h.assoc (times G n x) x,
      ← h.assoc (times G n y) x y, h.comm (times G n y) x, h.assoc x]

theorem zeroMul (h : Laws G s) (n : ℕ) :
    times G n (unitPt G s) = unitPt G s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mul G (times G n (unitPt G s)) (unitPt G s) = _
    rw [ih, h.left_unit]

theorem transport (f : U ⟶ T) (x y : Pt p s) (a b : Pt p r)
    (hx : f ≫ x.val = a.val) (hy : f ≫ y.val = b.val) :
    f ≫ (mul G x y).val = (mul G a b).val := by
  change f ≫ pullback.lift x.val y.val (x.property.trans y.property.symm) ≫ G.M =
    pullback.lift a.val b.val (a.property.trans b.property.symm) ≫ G.M
  rw [← Category.assoc]
  apply congrArg (fun z => z ≫ G.M)
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hx]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hy]

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem kernelTranslation (laws : ∀ (T : Scheme.{0}) (t : T ⟶ S), Laws G t) (N : ℕ) :
    let m := mMap G (2*N)
    let q := pullback.snd m G.e
    ∃ e : pullback m m ≅ pullback p q,
      e.hom ≫ pullback.fst p q = pullback.fst m m ∧
      e.inv ≫ pullback.fst m m = pullback.fst p q ∧
      ∃ h : pullback.fst p q ≫ p = (pullback.snd p q ≫ pullback.fst m G.e) ≫ p,
        e.inv ≫ pullback.snd m m =
          pullback.lift (pullback.fst p q) (pullback.snd p q ≫ pullback.fst m G.e) h ≫ G.M := by
  intro m q
  let n := 2*N
  have mp : m ≫ p = p :=
    (Q473Plus.Effect.Payload.HilbertGroup.multiplication G.M G.hM G.e G.he n).property
  let k := pullback.fst m G.e
  have km : k ≫ m = q ≫ G.e := pullback.condition
  have kp : k ≫ p = q := by
    calc
      _ = k ≫ m ≫ p := by rw [mp]
      _ = q := by rw [← Category.assoc, km, Category.assoc, G.he, Category.comp_id]
  let s₁ := pullback.fst m m ≫ p
  let x : Pt p s₁ := ⟨pullback.fst m m, rfl⟩
  let y : Pt p s₁ := ⟨pullback.snd m m, by
    have h := congrArg (fun z => z ≫ p) (pullback.condition (f := m) (g := m))
    rw [Category.assoc, Category.assoc, mp] at h
    exact h.symm⟩
  have h₁ := laws _ s₁
  have eqxy : times G n y = times G n x := by
    apply Subtype.ext
    rw [← evalM, ← evalM]
    exact (pullback.condition (f := m) (g := m)).symm
  let d := mul G (invPt G x) y
  have dm : d.val ≫ m = s₁ ≫ G.e := by
    change d.val ≫ mMap G n = (unitPt G s₁).val
    rw [evalM]
    apply congrArg Subtype.val
    unfold d
    rw [additive G h₁, eqxy, ← additive G h₁, h₁.left_inv, zeroMul G h₁]
  let l := pullback.lift d.val s₁ dm
  have lq : l ≫ q = s₁ := pullback.lift_snd _ _ _
  have lk : l ≫ k = d.val := pullback.lift_fst _ _ _
  let F := pullback.lift x.val l (x.property.trans lq.symm)
  let s₂ := pullback.fst p q ≫ p
  let a : Pt p s₂ := ⟨pullback.fst p q, rfl⟩
  let b : Pt p s₂ := ⟨pullback.snd p q ≫ k, by
    rw [Category.assoc, kp]
    exact (pullback.condition (f := p) (g := q)).symm⟩
  have h₂ := laws _ s₂
  have bz : times G n b = unitPt G s₂ := by
    apply Subtype.ext
    rw [← evalM]
    change (pullback.snd p q ≫ k) ≫ m = (pullback.fst p q ≫ p) ≫ G.e
    rw [Category.assoc, km, pullback.condition (f := p) (g := q), Category.assoc]
  let c := mul G a b
  have cm : a.val ≫ m = c.val ≫ m := by
    change a.val ≫ mMap G n = c.val ≫ mMap G n
    rw [evalM, evalM G n c]
    unfold c
    rw [additive G h₂, bz, h₂.comm, h₂.left_unit]
  let H := pullback.lift a.val c.val cm
  have Fa : F ≫ a.val = x.val := pullback.lift_fst _ _ _
  have Fl : F ≫ pullback.snd p q = l := pullback.lift_snd _ _ _
  have Fb : F ≫ b.val = d.val := by
    change F ≫ pullback.snd p q ≫ k = _
    rw [← Category.assoc, Fl, lk]
  have Hx : H ≫ x.val = a.val := pullback.lift_fst _ _ _
  have Hy : H ≫ y.val = c.val := pullback.lift_snd _ _ _
  have FH : F ≫ H = 𝟙 _ := by
    apply pullback.hom_ext
    · change (F ≫ H) ≫ x.val = 𝟙 _ ≫ x.val
      rw [Category.assoc, Hx, Fa, Category.id_comp]
    · change (F ≫ H) ≫ y.val = 𝟙 _ ≫ y.val
      rw [Category.assoc, Hy, Category.id_comp]
      refine (transport G F a b x d Fa Fb).trans ?_
      unfold d
      rw [← h₁.assoc, h₁.comm x (invPt G x), h₁.left_inv, h₁.left_unit]
  have HF : H ≫ F = 𝟙 _ := by
    apply pullback.hom_ext
    · change (H ≫ F) ≫ a.val = 𝟙 _ ≫ a.val
      rw [Category.assoc, Fa, Hx, Category.id_comp]
    · rw [Category.assoc, Fl, Category.id_comp]
      apply pullback.hom_ext
      · change (H ≫ l) ≫ k = b.val
        rw [Category.assoc, lk]
        have hi : H ≫ (invPt G x).val = (invPt G a).val := by
          change H ≫ x.val ≫ G.i = a.val ≫ G.i
          rw [← Category.assoc, Hx]
        refine (transport G H (invPt G x) y (invPt G a) c hi Hy).trans ?_
        unfold c
        rw [← h₂.assoc, h₂.left_inv, h₂.left_unit]
      · change (H ≫ l) ≫ q = pullback.snd p q ≫ q
        rw [Category.assoc, lq]
        change H ≫ x.val ≫ p = _
        rw [← Category.assoc, Hx]
        exact pullback.condition
  exact ⟨⟨F,H,FH,HF⟩, Fa, Hx, a.property.trans b.property.symm, Hy⟩

end
end Q473.LocalLaws1240.Translation
