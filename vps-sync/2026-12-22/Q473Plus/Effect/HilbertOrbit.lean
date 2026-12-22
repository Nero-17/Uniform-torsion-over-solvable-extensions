import Q473Plus.Effect.FrameMove
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r p : ℕ}

theorem hilbert_orbit_frames (c : R → k) (q : Query R (Fin p))
    (move : ((Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) → (Fin p → Ω) → Fin p → Ω)
    (stable : ∀ f x, holds c q x → holds c q (move f x))
    (unit : ∀ x, holds c q x → move (LinearEquiv.refl Ω _) x = x)
    (comp : ∀ f g x, holds c q x → move g (move f x) = move (f.trans g) x) :
    ∃ (Y : Set (Fin p → Ω)) (embed : Y → ((Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) → Fin p → Ω),
      (∀ y f, embed y f = move f y.val) ∧
      (∀ y z f g, embed y f = embed z g → y = z) ∧
      (∀ x, holds c q x ↔ ∃ y f, embed y f = x) ∧
      (∀ y : Y, holds c q y.val) := by
  classical
  let T := {x : Fin p → Ω // holds c q x}
  let E : Setoid T := {
    r := fun x y => ∃ f, move f x.val = y.val
    iseqv := {
      refl := fun x => ⟨_,unit _ x.property⟩
      symm := by
        rintro x y ⟨f,h⟩
        refine ⟨f.symm,?_⟩
        rw [← h,comp _ _ _ x.property, LinearEquiv.self_trans_symm,unit _ x.property]
      trans := by
        rintro x y z ⟨f,h⟩ ⟨g,e⟩
        exact ⟨f.trans g, by rw [← comp _ _ _ x.property,h,e]⟩ } }
  let rep : Quotient E → Fin p → Ω := fun a => a.out.val
  let Y := Set.range rep
  refine ⟨Y,fun y f => move f y.val,fun _ _ => rfl,?_,?_,?_⟩
  · rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ f g h
    have e : a = b := by
      rw [← Quotient.out_eq a, ← Quotient.out_eq b]
      apply Quotient.sound
      refine ⟨f.trans g.symm,?_⟩
      change move f a.out.val = move g b.out.val at h
      rw [← comp _ _ _ a.out.property,h,comp _ _ _ b.out.property,
        LinearEquiv.self_trans_symm,unit _ b.out.property]
    exact Subtype.ext (congrArg rep e)
  · intro x
    constructor
    · intro hx
      let t : T := ⟨x,hx⟩
      let a := Quotient.mk E t
      have h : E.r a.out t := Quotient.exact (Quotient.out_eq a)
      exact ⟨⟨rep a,a,rfl⟩,h⟩
    · rintro ⟨⟨_,a,rfl⟩,f,rfl⟩
      exact stable _ _ a.out.property
  · rintro ⟨_,a,rfl⟩
    exact a.out.property
end Q473Plus.Effect.Atlas.Query

namespace Q473Plus.Effect.Atlas.Query
open RankTables
variable {R k Ω Y : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {r p l m s : ℕ} {W : Y → Type} [∀ y, AddCommGroup (W y)] [∀ y, Module Ω (W y)]

theorem hilbert_representatives (c : R → k) (one : R)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (b : Fin s → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (slots : Fin m → Fin r → Fin p)
    (embed : ∀ y, (W y ≃ₗ[Ω] (Fin r → Ω)) → Fin p → Ω)
    (S : ∀ y, Set (Fin 1 → W y)) (G : ∀ y, Set (Fin 3 → W y))
    (hs : ∀ y f z, holds c (coneQuery one a) (Sum.elim (embed y f) z) ↔ inFrame f z ∈ S y)
    (hg : ∀ y f z, holds c (coneQuery one b) (Sum.elim (embed y f) z) ↔ inFrame f z ∈ G y)
    (v : ∀ y, Fin m → W y) (hv : ∀ y i, v y i ≠ 0)
    (marks : ∀ y i f, embed y f ∘ slots i = normalizeProjective (f (v y i)) (by simp [hv]))
    (valid : Query R (Fin p)) (ok : ∀ y f, holds c valid (embed y f))
    (cover : ∀ x, holds c valid x → ∃ y f, embed y f = x)
    (sep : ∀ u y : Fin p → Ω, holds c valid u → holds c valid y →
      coneIdeal c a u = coneIdeal c a y → coneIdeal c b u = coneIdeal c b y →
      (∀ i, u ∘ slots i = y ∘ slots i) → u = y) :
    ∃ (T : Set (Fin p → Ω)) (choose : T → Y),
      (∀ x y f g, embed (choose x) f = embed (choose y) g → x = y) ∧
      (∀ x, holds c valid x ↔ ∃ t f, embed (choose t) f = x) := by
  classical
  obtain ⟨move,act⟩ := exists_frame_move c one a b slots embed S G hs hg v hv marks valid ok sep
  have stable : ∀ g x, holds c valid x → holds c valid (move g x) := by
    intro g x hx
    obtain ⟨y,f,rfl⟩ := cover x hx
    rw [act]
    exact ok _ _
  have unit : ∀ x, holds c valid x → move (LinearEquiv.refl Ω _) x = x := by
    intro x hx
    obtain ⟨y,f,rfl⟩ := cover x hx
    rw [act]
    all_goals exact congrArg (embed y) (by ext w; rfl)
  have comp : ∀ f g x, holds c valid x → move g (move f x) = move (f.trans g) x := by
    intro f g x hx
    obtain ⟨y,e,rfl⟩ := cover x hx
    rw [act,act,act]
    all_goals exact congrArg (embed y) (by ext w; rfl)
  obtain ⟨T,E,hE,forget,all,ht⟩ := hilbert_orbit_frames c valid move stable unit comp
  choose pick frame he using fun t : T => cover t.val (ht t)
  have rep (t : T) (g) : E t g = embed (pick t) ((frame t).trans g) := by
    rw [hE,← he t,act]
  refine ⟨T,pick,?_,?_⟩
  · intro x y f g h
    apply forget x y ((frame x).symm.trans f) ((frame y).symm.trans g)
    rw [rep,rep]
    have eq (t : T) (u : W (pick t) ≃ₗ[Ω] (Fin r → Ω)) :
        (frame t).trans ((frame t).symm.trans u) = u := by
      ext w
      simp
    rw [eq,eq,h]
  · intro x
    constructor
    · intro hx
      obtain ⟨t,g,rfl⟩ := (all x).mp hx
      exact ⟨t,_,(rep t g).symm⟩
    · rintro ⟨t,f,rfl⟩
      exact ok _ _
end Q473Plus.Effect.Atlas.Query


namespace Q473Plus.Effect.Atlas.Query
open RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {r p l m s : ℕ}

theorem hilbert_valid_frames (c : R → k) (one : R)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (b : Fin s → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (slots : Fin m → Fin r → Fin p)
    (valid : Query R (Fin p))
    (nz : ∀ x : Fin p → Ω, holds c valid x → ∀ i, x ∘ slots i ≠ 0)
    (normalized : ∀ x : Fin p → Ω, ∀ h : holds c valid x, ∀ i,
      x ∘ slots i = normalizeProjective (x ∘ slots i) (nz x h i))
    (transform : ∀ x : Fin p → Ω, ∀ h : holds c valid x,
      ∀ f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω), ∃ y : Fin p → Ω, holds c valid y ∧
        (∀ z, holds c (coneQuery one a) (Sum.elim y z) ↔
          holds c (coneQuery one a) (Sum.elim x (Function.uncurry (inFrame f z)))) ∧
        (∀ z, holds c (coneQuery one b) (Sum.elim y z) ↔
          holds c (coneQuery one b) (Sum.elim x (Function.uncurry (inFrame f z)))) ∧
        ∀ i, y ∘ slots i = normalizeProjective (f (x ∘ slots i)) (by simp [nz x h i]))
    (sep : ∀ u y : Fin p → Ω, holds c valid u → holds c valid y →
      coneIdeal c a u = coneIdeal c a y → coneIdeal c b u = coneIdeal c b y →
      (∀ i, u ∘ slots i = y ∘ slots i) → u = y) :
    ∃ (T : Set (Fin p → Ω)) (base : T → Fin p → Ω)
      (embed : T → ((Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) → Fin p → Ω),
      (∀ t, holds c valid (base t)) ∧
      (∀ t f z, holds c (coneQuery one a) (Sum.elim (embed t f) z) ↔
        holds c (coneQuery one a) (Sum.elim (base t) (Function.uncurry (inFrame f z)))) ∧
      (∀ t f z, holds c (coneQuery one b) (Sum.elim (embed t f) z) ↔
        holds c (coneQuery one b) (Sum.elim (base t) (Function.uncurry (inFrame f z)))) ∧
      (∀ t i f, ∃ h, embed t f ∘ slots i = normalizeProjective (f (base t ∘ slots i)) h) ∧
      (∀ t u f g, embed t f = embed u g → t = u) ∧
      (∀ x, holds c valid x ↔ ∃ t f, embed t f = x) := by
  classical
  let Y := {x : Fin p → Ω // holds c valid x}
  let e := LinearEquiv.refl Ω (Fin r → Ω)
  have tr (x : Y) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) :
      ∃ y : Fin p → Ω, holds c valid y ∧
        (∀ z, holds c (coneQuery one a) (Sum.elim y z) ↔
          holds c (coneQuery one a) (Sum.elim x.val (Function.uncurry (inFrame f z)))) ∧
        (∀ z, holds c (coneQuery one b) (Sum.elim y z) ↔
          holds c (coneQuery one b) (Sum.elim x.val (Function.uncurry (inFrame f z)))) ∧
        (∀ i, y ∘ slots i = normalizeProjective (f (x.val ∘ slots i)) (by simp [nz _ x.property i])) ∧
        (f = e → y = x.val) := by
    by_cases hf : f = e
    · subst f
      exact ⟨x.val,x.property,fun _ => Iff.rfl,fun _ => Iff.rfl,
        normalized _ x.property,fun _ => rfl⟩
    obtain ⟨y,hy,ha,hb,hm⟩ := transform x.val x.property f
    exact ⟨y,hy,ha,hb,hm,fun h => (hf h).elim⟩
  choose embed ok ha hb hm hid using tr
  have cover (x : Fin p → Ω) (hx : holds c valid x) : ∃ t f, embed t f = x :=
    ⟨⟨x,hx⟩,e,hid _ _ rfl⟩
  obtain ⟨T,pick,forget,hv⟩ := hilbert_representatives (Y := Y)
    (W := fun _ => Fin r → Ω) c one a b slots embed
    (fun x => {u | holds c (coneQuery one a) (Sum.elim x.val (Function.uncurry u))})
    (fun x => {u | holds c (coneQuery one b) (Sum.elim x.val (Function.uncurry u))})
    ha hb (fun x i => x.val ∘ slots i) (fun x => nz _ x.property)
    (fun x i f => hm x f i) valid ok cover sep
  exact ⟨T,fun t => (pick t).val,fun t => embed (pick t),fun t => (pick t).property,
    fun t => ha (pick t),fun t => hb (pick t),fun t i f => ⟨_,hm (pick t) f i⟩,forget,hv⟩
end Q473Plus.Effect.Atlas.Query

