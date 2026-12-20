import HilbertReal24FrameGlue

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

variable {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {K R : Type} [Field K] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}

/-- The decoder and the target frames are defined only in one fibre.
Only local chart codes over this structure map need a presentation. -/
structure HilbertReal24Fibre {F : Type} [Field F]
    (D : HilbertReal24Frames u U F R n r orbit)
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) (f : ∀ i, U.X i ⟶ Y)
    (t : Spec (.of F) ⟶ Spec (.of K)) (valid : Query R (Fin n)) where
  point : {z : Fin n → F // Query.holds D.c valid z} →
    {y : Spec (.of F) ⟶ Y // y ≫ q = t}
  V : {y : Spec (.of F) ⟶ Y // y ≫ q = t} → Type
  [add : ∀ y, AddCommGroup (V y)]
  [modF : ∀ y, Module F (V y)]
  embed : ∀ y, (V y ≃ₗ[F] (Fin r → F)) → Fin n → F
  act : ∀ y, HilbertFrameAction D.c orbit (embed y)
  recover : ∀ y a, ∃ h : Query.holds D.c valid (embed y a), point ⟨_,h⟩ = y
  localFrame : ∀ (i : U.I₀) (x : Spec (.of F) ⟶ U.X i),
    (x ≫ U.f i) ≫ p = t → ∃ y : {y : Spec (.of F) ⟶ Y // y ≫ q = t}, ∃ a,
      y.val = x ≫ f i ∧ embed y a = D.read i x

attribute [local instance] HilbertReal24Fibre.add HilbertReal24Fibre.modF
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

theorem hilbert_real24_fibre_glue
    [IsReduced X] (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsSeparated q]
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F] (_ : Spec (.of F) ⟶ Spec (.of K)),
      HilbertReal24Frames u U F R n r orbit)
    (valid : Query R (Fin n))
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F] (t : Spec (.of F) ⟶ Spec (.of K)),
      HilbertReal24Fibre (data F t) p q f t valid) :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p := by
  refine hilbert_glue_over U p q f ?_ mapBase
  intro i j
  letI := hilbert_overlap_reduced U i j
  refine hilbertPointEquality q _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, mapBase, mapBase, ← Category.assoc,
      pullback.condition, Category.assoc]
  · intro F _ _ z
    rw [← Category.assoc, ← Category.assoc]
    let x := z ≫ pullback.fst (U.f i) (U.f j)
    let y := z ≫ pullback.snd (U.f i) (U.f j)
    have same : x ≫ U.f i = y ≫ U.f j := by
      dsimp only [x,y]
      rw [Category.assoc, Category.assoc, pullback.condition]
    let t := (x ≫ U.f i) ≫ p
    let D := data F t
    let C := classes F t
    obtain ⟨a,b,ha,hb⟩ := C.localFrame i x rfl
    obtain ⟨a',b',ha',hb'⟩ := C.localFrame j y (congrArg (fun v => v ≫ p) same.symm)
    have h : Query.holds D.c orbit (Sum.elim (C.embed a b) (C.embed a' b')) := by
      rw [hb,hb']
      exact hilbert_real24_transition u U D.c orbit D.V D.sections D.encode
        D.invariant D.act i j x y same (D.frame i x) (D.frame j y)
    obtain ⟨w,hw⟩ := (C.act a).reflect b (C.embed a' b') h
    obtain ⟨_,e₁⟩ := C.recover a (b.trans w)
    obtain ⟨_,e₂⟩ := C.recover a' b'
    have eq : a = a' := e₁.symm.trans ((congrArg C.point (Subtype.ext hw)).trans e₂)
    exact ha.symm.trans ((congrArg Subtype.val eq).trans ha')

end Q473Plus.Effect.Payload
