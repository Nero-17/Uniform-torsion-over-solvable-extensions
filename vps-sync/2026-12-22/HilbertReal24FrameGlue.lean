import HilbertReal24Transition
import HilbertReal24Glue

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

structure HilbertReal24Frames {X E : Scheme.{0}} (u : E ⟶ X) (U : X.OpenCover.{0})
    (L R : Type) [Field L] (n r : ℕ) (orbit : Query R (Fin n ⊕ Fin n)) where
  c : R → L
  V : Scheme.{0} → Type
  [add : ∀ T, AddCommGroup (V T)]
  [modL : ∀ T, Module L (V T)]
  sections : ∀ {T T' : Scheme.{0}}, (T ≅ T') → (V T' ≃ₗ[L] V T)
  encode : ∀ T : Scheme.{0}, (T ⟶ E) → (T ⟶ Spec (.of L)) →
    (V T ≃ₗ[L] (Fin r → L)) → Fin n → L
  invariant : ∀ {T T' : Scheme.{0}} (e : T ≅ T') (a : T' ⟶ E)
      (s : T' ⟶ Spec (.of L)) (b : V T ≃ₗ[L] (Fin r → L)),
      encode T' a s ((sections e).trans b) = encode T (e.hom ≫ a) (e.hom ≫ s) b
  act : ∀ x : Spec (.of L) ⟶ X,
      HilbertFrameAction c orbit (encode _ (pullback.fst u x) (pullback.snd u x))
  frame : ∀ (i : U.I₀) (x : Spec (.of L) ⟶ U.X i),
    V (pullback (pullback.snd u (U.f i)) x) ≃ₗ[L] (Fin r → L)

attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

variable {X E : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {L R : Type} [Field L] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}

noncomputable def HilbertReal24Frames.read (D : HilbertReal24Frames u U L R n r orbit)
    (i : U.I₀) (x : Spec (.of L) ⟶ U.X i) : Fin n → L :=
  D.encode _ (pullback.fst (pullback.snd u (U.f i)) x ≫ pullback.fst u (U.f i))
    (pullback.snd (pullback.snd u (U.f i)) x) (D.frame i x)

theorem hilbert_real24_frame_glue {K : Type} [Field K] {Y : Scheme.{0}}
    [IsReduced X] (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsSeparated q]
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames u U F R n r orbit)
    (invariant : ∀ (F : Type) [Field F] [IsAlgClosed F] (i j : U.I₀)
      (x : Spec (.of F) ⟶ U.X i) (y : Spec (.of F) ⟶ U.X j),
      Query.holds (data F).c orbit (Sum.elim ((data F).read i x) ((data F).read j y)) →
      x ≫ f i = y ≫ f j) :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p := by
  refine hilbert_glue_over U p q f ?_ mapBase
  intro i j
  letI := hilbert_overlap_reduced U i j
  refine hilbertPointEquality q _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, mapBase, mapBase, ← Category.assoc,
      pullback.condition, Category.assoc]
  · intro F _ _ z
    rw [← Category.assoc, ← Category.assoc]
    apply invariant F i j
    let D := data F
    exact hilbert_real24_transition u U D.c orbit D.V D.sections D.encode
      D.invariant D.act i j _ _ (by rw [Category.assoc, Category.assoc, pullback.condition])
        (D.frame i _) (D.frame j _)

end Q473Plus.Effect.Payload
