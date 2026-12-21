import AtlasSourceIntegral
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem sourceOpenStep {A B C D E T : Scheme.{0}}
    (f : A ⟶ C) (g : B ⟶ C) (p : D ⟶ T) (q : E ⟶ T)
    (i : A ⟶ D) (j : B ⟶ E) (k : C ⟶ T)
    [IsOpenImmersion i] [IsOpenImmersion j] [Mono k]
    (e : i ≫ p = f ≫ k) (h : j ≫ q = g ≫ k) :
    ∃ u : pullback f g ⟶ pullback p q, IsOpenImmersion u ∧
      u ≫ pullback.fst p q = pullback.fst f g ≫ i := by
  let t : pullback f g ≅ pullback (f ≫ k) (g ≫ k) :=
    { hom := pullback.lift (pullback.fst f g) (pullback.snd f g)
        (by simp only [← Category.assoc, pullback.condition])
      inv := pullback.lift (pullback.fst (f ≫ k) (g ≫ k)) (pullback.snd (f ≫ k) (g ≫ k))
        (by rw [← cancel_mono k, Category.assoc, Category.assoc, pullback.condition])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let r := pullback.fst p q
  let s := pullback.snd p q
  let a := pullback.fst r i
  let b := pullback.snd r i
  let c := pullback.fst (a ≫ s) j
  let d := pullback.snd (a ≫ s) j
  have ar : a ≫ r = b ≫ i := pullback.condition
  have cs : c ≫ a ≫ s = d ≫ j := pullback.condition
  have rs : r ≫ p = s ≫ q := pullback.condition
  let v := pullback.lift (c ≫ b) d (show (c ≫ b) ≫ (f ≫ k) = d ≫ (g ≫ k) by
    rw [← e, ← h, Category.assoc, ← Category.assoc b, ← ar, Category.assoc a, rs,
      ← Category.assoc a, ← Category.assoc c, cs, Category.assoc])
  let l := pullback.fst (f ≫ k) (g ≫ k)
  let m := pullback.snd (f ≫ k) (g ≫ k)
  let x := pullback.lift (l ≫ i) (m ≫ j) (show (l ≫ i) ≫ p = (m ≫ j) ≫ q by
    rw [Category.assoc,e,Category.assoc,h]; exact pullback.condition)
  let y := pullback.lift x l (show x ≫ r = l ≫ i by simp [x,r])
  let z := pullback.lift y m (show y ≫ a ≫ s = m ≫ j by simp [y,a,s,x])
  have zx : z ≫ c ≫ a = x := by simp [z,c,y,a]
  have xv : v ≫ x = c ≫ a := by
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc]
      simp [x,v,l,r,a,b,pullback.condition]
    · simp [x,v,m]
      exact cs.symm
  have vy : v ≫ y = c := by
    apply pullback.hom_ext
    · simpa only [Category.assoc,y,pullback.lift_fst] using xv
    · simp [y,v,l,b]
  let iso : pullback (f ≫ k) (g ≫ k) ≅ pullback (a ≫ s) j :=
    { hom := z
      inv := v
      hom_inv_id := by apply pullback.hom_ext <;> simp [v,z,c,y,b,d,l,m]
      inv_hom_id := by
        apply pullback.hom_ext
        · simpa only [Category.assoc,z,pullback.lift_fst,Category.id_comp] using vy
        · simp [z,v,m,d] }
  have ca : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (pullback.fst r i))
  have cc : IsOpenImmersion c := inferInstanceAs (IsOpenImmersion (pullback.fst (a ≫ s) j))
  have openIso : ∀ {X Y : Scheme.{0}} (e : X ≅ Y), IsOpenImmersion e.hom := by
    intro X Y e
    infer_instance
  have ht : IsOpenImmersion t.hom := openIso t
  have hu : IsOpenImmersion iso.hom := openIso iso
  have hc : IsOpenImmersion (c ≫ a) := IsOpenImmersion.comp c a
  have hi : IsOpenImmersion (iso.hom ≫ c ≫ a) := IsOpenImmersion.comp iso.hom _
  refine ⟨t.hom ≫ iso.hom ≫ c ≫ a, IsOpenImmersion.comp t.hom _, ?_⟩
  change _ ≫ r = _
  simp only [Category.assoc, ar]
  simp [iso,z,c,y,b,l,t]
theorem sourcePowerOpen {K : Type} [Field K] (F G : GeometricFamily K)
    (u : F.X ⟶ G.X) (v : F.B ⟶ G.B) [IsOpenImmersion u] [IsOpenImmersion v]
    (eq : u ≫ G.π = F.π ≫ v) (n : ℕ) :
    ∃ i : F.powers.W n ⟶ G.powers.W n, IsOpenImmersion i ∧
      i ≫ G.powers.q n = F.powers.q n ≫ v := by
  induction n with
  | zero =>
    refine ⟨v, inferInstance, ?_⟩
    change v ≫ 𝟙 G.B = 𝟙 F.B ≫ v
    simp
  | succ n ih =>
    obtain ⟨i,hi,ei⟩ := ih
    obtain ⟨j,hj,ej⟩ := sourceOpenStep (F.powers.q n) F.π (G.powers.q n) G.π i u v ei eq
    refine ⟨j, hj, ?_⟩
    change j ≫ (pullback.fst (G.powers.q n) G.π ≫ G.powers.q n) = (pullback.fst (F.powers.q n) F.π ≫ F.powers.q n) ≫ v
    rw [← Category.assoc, ej, Category.assoc, ei, Category.assoc]

theorem sourceOpenDominant {X Y : Scheme.{0}} (i : X ⟶ Y) [IsOpenImmersion i]
    [Nonempty X] [IrreducibleSpace Y] : IsDominant i :=
  ⟨(i.isOpenMap.isOpen_range).dense (Set.range_nonempty _)⟩
#print axioms sourcePowerOpen
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags



