import Q473.CountBridge.Weil
import Q473.CountBridge.Hereditary
import Q473.CountBridge.EtaleSections
import Q473.CountBridge.EtaleSplit

/-! # Coordinates on a fibre of a represented Weil restriction -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Q473.CountBridge

universe u
noncomputable section

variable {S B A W Y D T U : Scheme.{u}}
  {π : A ⟶ B} {β : B ⟶ S} {y : Y ⟶ S} {w : W ⟶ B}

private def evalSection {b : D ⟶ B} {s : D ⟶ A} (hs : s ≫ π = b) (q : U ⟶ D) :
    U ⟶ pullback (q ≫ b) π :=
  pullback.lift (𝟙 U) (q ≫ s) (by rw [Category.id_comp, Category.assoc, hs])

private def pullbackTest {a : T ⟶ B} {c : U ⟶ B} (π : A ⟶ B) (f : U ⟶ T)
    (hf : f ≫ a = c) : pullback c π ⟶ pullback a π :=
  pullback.lift (pullback.fst c π ≫ f) (pullback.snd c π)
    (by rw [Category.assoc, hf, pullback.condition])

/-- Naturality of the representing isomorphism on the underlying scheme maps. -/
private theorem weil_natural (e : WeilRepresentation π β y w)
    {a : T ⟶ B} {c : U ⟶ B} (f : U ⟶ T) (hf : f ≫ a = c)
    (j : T ⟶ W) (hj : j ≫ w = a) :
    (weilFiberEquiv e c ⟨f ≫ j, by rw [Category.assoc, hj, hf]⟩).val =
      pullbackTest π f hf ≫ (weilFiberEquiv e a ⟨j, hj⟩).val := by
  let t : Over.mk c ⟶ Over.mk a := Over.homMk f hf
  let p : Over.mk a ⟶ Over.mk w := Over.homMk j hj
  exact congrArg
    (fun z : Over.mk (pullback.snd c π ≫ π ≫ β) ⟶ Over.mk y => z.left)
    (e.hom.naturality_apply t.op p)

private theorem eval_natural (e : WeilRepresentation π β y w)
    {b : D ⟶ B} {s : D ⟶ A} (hs : s ≫ π = b)
    {τ : T ⟶ D} {q : U ⟶ D} (f : U ⟶ T) (hf : f ≫ τ = q)
    (j : T ⟶ W) (hj : j ≫ w = τ ≫ b) :
    evalSection hs q ≫ (weilFiberEquiv e (q ≫ b)
      ⟨f ≫ j, by rw [Category.assoc, hj, ← Category.assoc, hf]⟩).val =
      f ≫ evalSection hs τ ≫ (weilFiberEquiv e (τ ≫ b) ⟨j, hj⟩).val := by
  have h : f ≫ τ ≫ b = q ≫ b := by rw [← Category.assoc, hf]
  have hp : evalSection hs q ≫ pullbackTest π f h = f ≫ evalSection hs τ := by
    apply pullback.hom_ext
    · simp only [evalSection, pullbackTest, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, Category.comp_id, Category.id_comp]
    · simp only [evalSection, pullbackTest, Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, hf]
  rw [weil_natural e f h j hj, ← Category.assoc, hp, Category.assoc]

/-- A jointly epimorphic family of sections after every base change
    separates arbitrary test maps to a subscheme of the fibre. -/
theorem weil_eval_jointly_monic (e : WeilRepresentation π β y w)
    (b : D ⟶ B) {ι : Type u} (s : ι → (D ⟶ A)) (hs : ∀ i, s i ≫ π = b)
    (hepi : ∀ {V : Scheme.{u}} (q : V ⟶ D) (m n : pullback (q ≫ b) π ⟶ Y),
      (∀ i, pullback.lift (f := q ≫ b) (g := π) (𝟙 V) (q ≫ s i) (by simp [hs]) ≫ m =
        pullback.lift (f := q ≫ b) (g := π) (𝟙 V) (q ≫ s i) (by simp [hs]) ≫ n) → m = n)
    (τ : T ⟶ D) (j : T ⟶ W) (hj : j ≫ w = τ ≫ b) (hmono : JointlyMonic j τ) :
    ∃ xs : ι → (T ⟶ Y), (∀ i, xs i ≫ y = τ ≫ b ≫ β) ∧
      ∀ {V : Scheme.{u}} (f g : V ⟶ T), f ≫ τ = g ≫ τ →
        (∀ i, f ≫ xs i = g ≫ xs i) → f = g := by
  refine ⟨fun i => evalSection (hs i) τ ≫ (weilFiberEquiv e (τ ≫ b) ⟨j, hj⟩).val, ?_, ?_⟩
  · intro i
    rw [Category.assoc, (weilFiberEquiv e (τ ≫ b) ⟨j, hj⟩).property]
    simp only [evalSection, pullback.lift_snd_assoc, Category.assoc]
    rw [← Category.assoc (s i) π β, hs]
  · intro V f g hτ hxs
    apply hmono f g _ hτ
    have hf : (f ≫ j) ≫ w = (f ≫ τ) ≫ b := by rw [Category.assoc, hj, Category.assoc]
    have hg : (g ≫ j) ≫ w = (f ≫ τ) ≫ b := by rw [Category.assoc, hj, hτ, Category.assoc]
    have eq : (⟨f ≫ j, hf⟩ : {a : V ⟶ W // a ≫ w = (f ≫ τ) ≫ b}) = ⟨g ≫ j, hg⟩ := by
      apply (weilFiberEquiv e ((f ≫ τ) ≫ b)).injective
      apply Subtype.ext
      apply hepi
      intro i
      exact (eval_natural e (hs i) f (show f ≫ τ = f ≫ τ from rfl) j hj).trans
        ((hxs i).trans (eval_natural e (hs i) g hτ.symm j hj).symm)
    exact congrArg Subtype.val eq

/-- A geometric fibre of the represented Weil restriction along a finite
    étale morphism has a finite family of jointly separating evaluations. -/
theorem weil_eval_finite_etale {L : Type u} [Field L] [IsAlgClosed L]
    [IsFinite π] [Etale π] (e : WeilRepresentation π β y w) (b : ptSpec L ⟶ B)
    (τ : T ⟶ ptSpec L) (j : T ⟶ W) (hj : j ≫ w = τ ≫ b) (hmono : JointlyMonic j τ) :
    ∃ (ι : Type u), Finite ι ∧ ∃ xs : ι → (T ⟶ Y), (∀ i, xs i ≫ y = τ ≫ b ≫ β) ∧
      ∀ {V : Scheme.{u}} (f g : V ⟶ T), f ≫ τ = g ≫ τ →
        (∀ i, f ≫ xs i = g ≫ xs i) → f = g := by
  obtain ⟨ι, hι, s, hs, ho, hc⟩ := exists_finite_etale_sections π b
    (exists_section_through_point (pullback.fst b π))
  refine ⟨ι, hι, weil_eval_jointly_monic e b s hs ?_ τ j hj hmono⟩
  intro V q m n he
  exact jointly_epi_of_sections π b s hs ho hc q m n he

end
end Q473.CountBridge
