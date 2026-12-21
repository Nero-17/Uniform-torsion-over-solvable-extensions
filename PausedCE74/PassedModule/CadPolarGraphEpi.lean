import CadPolarGraphGlue

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Plus.Cad

theorem polar_graph_epi2970 {X Y XL YL : Scheme.{0}}
    (U : X.OpenCover) (V : Y.OpenCover)
    (f : ∀ i, U.X i ⟶ Y) (g : ∀ j, V.X j ⟶ X)
    (p : XL ⟶ X) (q : YL ⟶ Y) (e : XL ≅ YL)
    (hf : ∀ i, pullback.fst p (U.f i) ≫ e.hom ≫ q =
      pullback.snd p (U.f i) ≫ f i)
    (hg : ∀ j, pullback.fst q (V.f j) ≫ e.inv ≫ p =
      pullback.snd q (V.f j) ≫ g j)
    (hp : ∀ {T : Scheme.{0}} (t : T ⟶ X), Epi (pullback.snd p t))
    (hq : ∀ {T : Scheme.{0}} (t : T ⟶ Y), Epi (pullback.snd q t)) :
    ∃! r : X ≅ Y, (∀ i, U.f i ≫ r.hom = f i) ∧
      (∀ j, V.f j ≫ r.inv = g j) := by
  have readF : ∀ i {T : Scheme.{0}} (a : T ⟶ XL) (b : T ⟶ U.X i),
      a ≫ p = b ≫ U.f i → a ≫ e.hom ≫ q = b ≫ f i := by
    intro i T a b h
    simpa only [← Category.assoc, pullback.lift_fst, pullback.lift_snd] using
      congrArg (fun k => pullback.lift a b h ≫ k) (hf i)
  have readG : ∀ j {T : Scheme.{0}} (a : T ⟶ YL) (b : T ⟶ V.X j),
      a ≫ q = b ≫ V.f j → a ≫ e.inv ≫ p = b ≫ g j := by
    intro j T a b h
    simpa only [← Category.assoc, pullback.lift_fst, pullback.lift_snd] using
      congrArg (fun k => pullback.lift a b h ≫ k) (hg j)
  apply polar_graph_glue2970 U V f g
  · intro i j
    let a := pullback.fst (f i) (V.f j)
    let b := pullback.snd (f i) (V.f j)
    let c := pullback.fst p (a ≫ U.f i)
    let d := pullback.snd p (a ≫ U.f i)
    haveI : Epi d := hp _
    apply (cancel_epi d).1
    have h : c ≫ p = d ≫ a ≫ U.f i := pullback.condition
    have k := readF i c (d ≫ a) (by rw [Category.assoc]; exact h)
    have l := readG j (c ≫ e.hom) (d ≫ b) (by
      rw [Category.assoc, k, Category.assoc, Category.assoc, show a ≫ f i = b ≫ V.f j from pullback.condition])
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, h] using l
  · intro i j
    let a := pullback.fst (U.f i) (g j)
    let b := pullback.snd (U.f i) (g j)
    let c := pullback.fst q (b ≫ V.f j)
    let d := pullback.snd q (b ≫ V.f j)
    haveI : Epi d := hq _
    apply (cancel_epi d).1
    have h : c ≫ q = d ≫ b ≫ V.f j := pullback.condition
    have k := readG j c (d ≫ b) (by rw [Category.assoc]; exact h)
    have l := readF i (c ≫ e.inv) (d ≫ a) (by
      rw [Category.assoc, k, Category.assoc, Category.assoc, show a ≫ U.f i = b ≫ g j from pullback.condition])
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, h] using l.symm

end Q473Plus.Cad
