import s04_1240_1_flat_fiber_smooth
import s04_1240_1_smooth_component_open_cover
import s04_1240_1_smooth_normal_affine
import Q473Plus.Effect.RelativeGraph
import Q473Plus.Effect.SmoothReduced

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
namespace Q473.Graph1240
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {K : Type} [Field K] [CharZero K] {X Y S A G : Scheme.{0}}

def GeomBij (f : X ⟶ Y) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L],
    Function.Bijective (fun g : Spec (.of L) ⟶ X => g ≫ f)

lemma baseChange {C : Scheme.{0}} (f : X ⟶ Y) (i : C ⟶ Y) (points : GeomBij f) :
    GeomBij (pullback.snd f i) := by
  intro L _ _
  constructor
  · intro a b hab
    change a ≫ pullback.snd f i = b ≫ pullback.snd f i at hab
    apply pullback.hom_ext
    · apply (points L).1
      change (a ≫ pullback.fst f i) ≫ f = (b ≫ pullback.fst f i) ≫ f
      simpa only [Category.assoc, pullback.condition] using congrArg (fun z => z ≫ i) hab
    · exact hab
  · intro y
    obtain ⟨x, hx⟩ := (points L).2 (y ≫ i)
    change x ≫ f = y ≫ i at hx
    exact ⟨pullback.lift x y hx, pullback.lift_snd _ _ _⟩

lemma compactIso (f : X ⟶ Y) (π : Y ⟶ Spec (.of K))
    [IsProper f] [IsReduced X] [Smooth π] [QuasiCompact π] (points : GeomBij f) :
    IsIso f := by
  obtain ⟨𝒰, hint, _⟩ := Q473.Smooth1240.integral_component_cover π
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms _) 𝒰).mpr fun i => ?_
  letI := hint i
  letI := baseField (𝒰.f i ≫ π)
  haveI : CharZero (𝒰.X i).functionField :=
    charZero_of_injective_algebraMap (algebraMap K (𝒰.X i).functionField).injective
  haveI := isReduced_of_isOpenImmersion (pullback.fst f (𝒰.f i))
  exact proper_graph_iso (pullback.snd f (𝒰.f i))
    (fun U hU hne => by
      letI := hne
      exact Q473.SmoothNormal1240.affine (𝒰.f i ≫ π) U hU)
    (baseChange f (𝒰.f i) points)

lemma smoothIso (f : X ⟶ Y) (π : Y ⟶ Spec (.of K))
    [IsProper f] [IsReduced X] [Smooth π] (points : GeomBij f) : IsIso f := by
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms _)
    Y.affineCover).mpr fun i => ?_
  haveI := isReduced_of_isOpenImmersion (pullback.fst f (Y.affineCover.f i))
  exact compactIso (pullback.snd f (Y.affineCover.f i)) (Y.affineCover.f i ≫ π)
    (baseChange f (Y.affineCover.f i) points)

def FibSmooth (p : A ⟶ S) : Prop :=
  ∀ s : S, Smooth (pullback.snd (p.fiberToSpecResidueField s)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (S.residueField s) (AlgebraicClosure (S.residueField s))))))

abbrev Pt (p : A ⟶ S) {T : Scheme.{0}} (s : T ⟶ S) := {x : T ⟶ A // x ≫ p = s}

variable (p : A ⟶ S) (a b c : G ⟶ A)

/-- Geometric fibers are graphs of group addition. -/
def FiberGraph : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] (s : Spec (.of L) ⟶ S),
    ∃ law : AddGroup (Pt p s), letI := law; ∀ x y : Pt p s,
      (∃! g : Spec (.of L) ⟶ G, g ≫ a = x.val ∧ g ≫ b = y.val) ∧
      ∀ g : Spec (.of L) ⟶ G, g ≫ a = x.val → g ≫ b = y.val →
        g ≫ c = (x + y).val

def UniquePairs (a b : G ⟶ A) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] (s : Spec (.of L) ⟶ S) (x y : Pt p s),
    ∃! g : Spec (.of L) ⟶ G, g ≫ a = x.val ∧ g ≫ b = y.val

lemma translate (hab : a ≫ p = b ≫ p) (hf : FiberGraph p a b c) :
    UniquePairs p a c := by
  intro L _ _ s x z
  obtain ⟨law,h⟩ := hf L s
  letI := law
  let y : Pt p s := -x + z
  have hy : x + y = z := by simp [y]
  obtain ⟨g, hg, hu⟩ := (h x y).1
  refine ⟨g, ⟨hg.1, ?_⟩, ?_⟩
  · rw [(h x y).2 g hg.1 hg.2, hy]
  · rintro t ⟨hta, htc⟩
    let w : Pt p s := ⟨t ≫ b, by rw [Category.assoc, ← hab, ← Category.assoc, hta, x.property]⟩
    have hw : x + w = z := Subtype.ext (((h x w).2 t hta rfl).symm.trans htc)
    exact hu t ⟨hta, congrArg Subtype.val (add_left_cancel (hw.trans hy.symm))⟩

lemma pairsBij (hab : a ≫ p = b ≫ p) (h : UniquePairs p a b) :
    GeomBij (pullback.lift a b hab) := by
  intro L _ _
  let f := pullback.lift a b hab
  have lift (u : Spec (.of L) ⟶ pullback p p) :
      ∃! t : Spec (.of L) ⟶ G, t ≫ f = u := by
    let s := u ≫ pullback.fst p p ≫ p
    let x : Pt p s := ⟨u ≫ pullback.fst p p, Category.assoc _ _ _⟩
    let y : Pt p s := ⟨u ≫ pullback.snd p p, by rw [Category.assoc, ← pullback.condition] <;> rfl⟩
    obtain ⟨t, ht, hu⟩ := h L s x y
    refine ⟨t, ?_, ?_⟩
    · apply pullback.hom_ext
      · simpa only [f, Category.assoc, pullback.lift_fst] using ht.1
      · simpa only [f, Category.assoc, pullback.lift_snd] using ht.2
    · intro v hv
      apply hu
      constructor
      · change v ≫ a = u ≫ pullback.fst p p
        rw [← hv, Category.assoc, show f ≫ pullback.fst p p = a from pullback.lift_fst _ _ _]
      · change v ≫ b = u ≫ pullback.snd p p
        rw [← hv, Category.assoc, show f ≫ pullback.snd p p = b from pullback.lift_snd _ _ _]
  exact ⟨fun {x y} hxy => (lift (y ≫ f)).unique hxy rfl, fun u => (lift u).exists⟩

/-- Both projections of the same graph recover morphisms over S.
The second one identifies the graph with the target of the shear. -/
theorem recover (π : S ⟶ Spec (.of K)) [Smooth π]
    [Flat p] [LocallyOfFinitePresentation p] [IsProper p]
    [Flat (a ≫ p)] [LocallyOfFinitePresentation (a ≫ p)] [IsProper (a ≫ p)]
    (hp : FibSmooth p) (hg : FibSmooth (a ≫ p))
    (hab : a ≫ p = b ≫ p) (hac : a ≫ p = c ≫ p)
    (hf : FiberGraph p a b c) (e : S ⟶ A) (he : e ≫ p = 𝟙 S) :
    Smooth p ∧ Smooth (a ≫ p) ∧ Smooth (p ≫ π) ∧ Smooth ((a ≫ p) ≫ π) ∧
    IsIso (pullback.lift a b hab) ∧ IsIso (pullback.lift a c hac) ∧
    ∃ (m : pullback p p ⟶ A) (n : A ⟶ A),
      pullback.lift a b hab ≫ m = c ∧ m ≫ p = pullback.fst p p ≫ p ∧
      ∃ hn : n ≫ p = p, pullback.lift (𝟙 A) n (by rw [Category.id_comp, hn]) ≫ m = p ≫ e := by
  haveI := Q473Fiber1240.smooth_of_geometric_fibers p hp
  haveI := Q473Fiber1240.smooth_of_geometric_fibers (a ≫ p) hg
  haveI := Q473Plus.Effect.RankTables.smoothReduced ((a ≫ p) ≫ π)
  let q := pullback.fst p p ≫ p
  haveI : Smooth q := by unfold q; infer_instance
  haveI : IsSeparated q := by unfold q; infer_instance
  let u := pullback.lift a b hab
  let v := pullback.lift a c hac
  have hu : u ≫ q = a ≫ p := by simp [u,q]
  have hv : v ≫ q = a ≫ p := by simp [v,q]
  haveI : IsProper (u ≫ q) := by rw [hu]; infer_instance
  haveI : IsProper (v ≫ q) := by rw [hv]; infer_instance
  haveI : IsProper u := IsProper.of_comp u q
  haveI : IsProper v := IsProper.of_comp v q
  haveI : IsIso u := smoothIso u (q ≫ π) (pairsBij p a b hab (by
    intro L _ _ s x y
    obtain ⟨_, h⟩ := hf L s
    exact (h x y).1))
  haveI : IsIso v := smoothIso v (q ≫ π) (pairsBij p a c hac (translate p a b c hab hf))
  let m := inv u ≫ c
  have hm : u ≫ m = c := by simp [m]
  have hmp : m ≫ p = q := by rw [← cancel_epi u, ← Category.assoc, hm, hu, hac]
  let j : A ⟶ pullback p p := pullback.lift (𝟙 A) (p ≫ e) (by simp [he])
  let t := j ≫ inv v
  have ht : t ≫ v = j := by simp [t]
  have hta : t ≫ a = 𝟙 A := by
    simpa only [v, j, Category.assoc, pullback.lift_fst] using
      congrArg (fun w => w ≫ pullback.fst p p) ht
  have htc : t ≫ c = p ≫ e := by
    simpa only [v, j, Category.assoc, pullback.lift_snd] using
      congrArg (fun w => w ≫ pullback.snd p p) ht
  have hn : (t ≫ b) ≫ p = p := by
    rw [Category.assoc, ← hab, ← Category.assoc, hta, Category.id_comp]
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    ‹IsIso u›, ‹IsIso v›, m, t ≫ b, hm, hmp, hn, ?_⟩
  have eq : pullback.lift (𝟙 A) (t ≫ b) (by rw [Category.id_comp, hn]) = t ≫ u := by
    apply pullback.hom_ext <;> simp [u, hta]
  rw [eq, Category.assoc, hm, htc]

end
end Q473.Graph1240
