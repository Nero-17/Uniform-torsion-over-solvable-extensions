import Q473Plus.Effect.BuildTower

namespace Q473.CE74.Ordered1010
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Q473Plus.Effect.Payload Q473Plus.Effect.Payload.GeometricFamily
noncomputable section

variable {K : Type} [Field K] (F : GeometricFamily K)
  (b : Spec (CommRingCat.of K) ⟶ F.B)

/-- All lifts, with no restriction to a selected finite sample or closed locus. -/
abbrev Fibre := {x : Spec (CommRingCat.of K) ⟶ F.X // x ≫ F.π = b}
abbrev Stage (i : ℕ) :=
  {z : Spec (CommRingCat.of K) ⟶ F.powers.W i // z ≫ F.powers.q i = b}

def «prefix» (i : ℕ) (z : Stage F b (i+1)) : Stage F b i :=
  ⟨z.val ≫ F.powers.p i, by rw [Category.assoc,F.powers.comp]; exact z.property⟩

def lastPoint (i : ℕ) (z : Stage F b (i+1)) : Fibre F b :=
  ⟨z.val ≫ F.powers.j i, by
    rw [Category.assoc,← (F.powers.cart i).w,F.powers.comp]
    exact z.property⟩

def extend (i : ℕ) (z : Stage F b i) (x : Fibre F b) : Stage F b (i+1) :=
  ⟨(F.powers.cart i).lift z.val x.val (z.property.trans x.property.symm), by
    rw [← F.powers.comp i,← Category.assoc,IsPullback.lift_fst,z.property]⟩

@[simp] theorem prefix_extend (i : ℕ) (z : Stage F b i) (x : Fibre F b) :
    «prefix» F b i (extend F b i z x) = z :=
  Subtype.ext (IsPullback.lift_fst ..)

@[simp] theorem last_extend (i : ℕ) (z : Stage F b i) (x : Fibre F b) :
    lastPoint F b i (extend F b i z x) = x :=
  Subtype.ext (IsPullback.lift_snd ..)

@[simp] theorem extend_eta (i : ℕ) (z : Stage F b (i+1)) :
    extend F b i («prefix» F b i z) (lastPoint F b i z) = z := by
  apply Subtype.ext
  apply (F.powers.cart i).hom_ext
  · exact IsPullback.lift_fst ..
  · exact IsPullback.lift_snd ..

def split (i : ℕ) : Stage F b (i+1) ≃ Fibre F b × Stage F b i where
  toFun z := (lastPoint F b i z,«prefix» F b i z)
  invFun a := extend F b i a.2 a.1
  left_inv := extend_eta F b i
  right_inv a := Prod.ext (last_extend F b i a.2 a.1) (prefix_extend F b i a.2 a.1)

def ordered : ∀ i : ℕ, Stage F b i ≃ (Fin i → Fibre F b)
  | 0 =>
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => ⟨b,Category.comp_id b⟩
      left_inv := by
        intro z
        apply Subtype.ext
        change b = z.val
        have h : z.val ≫ 𝟙 F.B = b := z.property
        exact h.symm.trans (Category.comp_id _)
      right_inv := fun _ => Subsingleton.elim _ _ }
  | i+1 => (split F b i).trans
      ((Equiv.prodCongr (Equiv.refl _) (ordered i)).trans
        (Fin.snocEquiv (fun _ : Fin (i+1) => Fibre F b)))

theorem zero (a : Fin 0 → Fibre F b) :
    ((ordered F b 0).symm a).val = b := rfl

theorem step (i : ℕ) (z : Stage F b (i+1)) :
    ordered F b (i+1) z =
      Fin.snoc (ordered F b i («prefix» F b i z)) (lastPoint F b i z) := by
  rw [ordered]
  rfl

theorem project (i : ℕ) (z : Stage F b (i+1)) (j : Fin i) :
    ordered F b (i+1) z j.castSucc = ordered F b i («prefix» F b i z) j := by
  rw [step,Fin.snoc_castSucc]

theorem projectLast (i : ℕ) (z : Stage F b (i+1)) :
    ordered F b (i+1) z (Fin.last i) = lastPoint F b i z := by
  rw [step,Fin.snoc_last]

theorem append (i : ℕ) (a : Fin i → Fibre F b) (x : Fibre F b) :
    (ordered F b (i+1)).symm (Fin.snoc a x) =
      extend F b i ((ordered F b i).symm a) x := by
  apply (ordered F b (i+1)).injective
  rw [Equiv.apply_symm_apply,step,prefix_extend,last_extend,Equiv.apply_symm_apply]

def extensions (i : ℕ) (z : Stage F b i) :
    Fibre F b ≃ {w : Stage F b (i+1) // «prefix» F b i w = z} where
  toFun x := ⟨extend F b i z x,prefix_extend F b i z x⟩
  invFun w := lastPoint F b i w.val
  left_inv := last_extend F b i z
  right_inv w := by
    apply Subtype.ext
    change extend F b i z (lastPoint F b i w.val) = w.val
    exact (congrArg (fun t => extend F b i t (lastPoint F b i w.val)) w.property.symm).trans
      (extend_eta F b i w.val)

/-- Membership in the very same exceptional set on the actual power. -/
theorem all_in_iff (n : ℕ) (Z : Set ↥(F.powers.W n)) :
    (∀ a : Fin n → Fibre F b,
      ((ordered F b n).symm a).val (IsLocalRing.closedPoint K) ∈ Z) ↔
    (∀ z : Stage F b n, z.val (IsLocalRing.closedPoint K) ∈ Z) := by
  constructor
  · intro h z
    simpa only [Equiv.symm_apply_apply] using h (ordered F b n z)
  · exact fun h a => h _

theorem extensions_in_iff (i : ℕ) (a : Fin i → Fibre F b)
    (Z : Set ↥(F.powers.W (i+1))) :
    (∀ x : Fibre F b, ((ordered F b (i+1)).symm (Fin.snoc a x)).val
      (IsLocalRing.closedPoint K) ∈ Z) ↔
    (∀ w : Stage F b (i+1), «prefix» F b i w = (ordered F b i).symm a →
      w.val (IsLocalRing.closedPoint K) ∈ Z) := by
  simp only [append]
  constructor
  · intro h w hw
    have e := h (lastPoint F b i w)
    rwa [← hw,extend_eta] at e
  · exact fun h x => h _ (prefix_extend F b i _ x)

end
end Q473.CE74.Ordered1010
