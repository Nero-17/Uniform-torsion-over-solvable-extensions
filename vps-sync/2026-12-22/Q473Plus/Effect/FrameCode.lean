import Q473Plus.Effect.CheckOrbit
namespace Q473Plus.Effect.Atlas
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p n : ℕ}
open Query

def frameGraph (frames : Query R (Fin p ⊕ Fin n)) (orbit : Query R (Fin p ⊕ Fin p)) :
    Query R (Fin p ⊕ Fin n) :=
  .some p (.both (rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) frames)
    (rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) orbit))

theorem frameGraph_spec (c : R → k) (frames : Query R (Fin p ⊕ Fin n))
    (orbit : Query R (Fin p ⊕ Fin p)) (t : Fin p → Ω) (x : Fin n → Ω) :
    holds c (frameGraph frames orbit) (Sum.elim t x) ↔
      ∃ s, holds c frames (Sum.elim s x) ∧ holds c orbit (Sum.elim s t) := by
  simp only [frameGraph,holds,holds_rename]
  apply exists_congr
  intro s
  have a : Sum.elim s (Sum.elim t x) ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) =
      Sum.elim s x := by funext i; cases i <;> rfl
  have b : Sum.elim s (Sum.elim t x) ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) =
      Sum.elim s t := by funext i; cases i <;> rfl
  rw [a,b]

theorem frame_code (c : R → k) (one : R) (solve : Query R Empty → Bool)
    (correct : ∀ q, solve q = true ↔ holds c q (Empty.elim : Empty → Ω))
    (qe : ∀ (I : Type) [Fintype I] (q : Query R I), ∃ a : Test R I,
      ∀ x : I → Ω, a.holds c x ↔ holds c q x)
    (valid : Query R (Fin p)) (orbit : Query R (Fin p ⊕ Fin p))
    (frames : Query R (Fin p ⊕ Fin n))
    {T : Type} (point : T → Fin n → Ω) (inj : Function.Injective point)
    (classify : (Fin p → Ω) → T → Prop)
    (exist : ∀ t, holds c valid t ↔ ∃ z, classify t z)
    (equiv : ∀ s t, holds c orbit (Sum.elim s t) ↔ ∃ z, classify s z ∧ classify t z)
    (unique : ∀ t z w, classify t z → classify t w → z = w)
    (localize : ∀ z, ∃ s, holds c frames (Sum.elim s (point z)))
    (sound : ∀ s x, holds c frames (Sum.elim s x) → ∃ z, classify s z ∧ point z = x) :
    ∃ D, checkOrbit solve one valid orbit D = true := by
  obtain ⟨base,hb⟩ := qe _ (.some p frames)
  obtain ⟨graph,hg⟩ := qe _ (frameGraph frames orbit)
  let D : PresentationCode R p := ⟨n,0,base,graph.relabel (Sum.map id Sum.inl)⟩
  have rel (t : Fin p → Ω) (x : Fin n → Ω) :
      Joint.relation D.2.2.2 c t x ↔ ∃ z, classify t z ∧ point z = x := by
    have aux (w : Fin 0 → Ω) :
        D.2.2.2.holds c (Sum.elim t (Sum.elim x w)) ↔
        holds c (frameGraph frames orbit) (Sum.elim t x) := by
      change (graph.relabel (Sum.map id Sum.inl)).holds c _ ↔ _
      rw [Test.holds_relabel,hg]
      have h : Sum.elim t (Sum.elim x w) ∘ Sum.map id Sum.inl = Sum.elim t x := by
        funext i; cases i <;> rfl
      rw [h]
    constructor
    · rintro ⟨w,hw⟩
      obtain ⟨s,hf,ho⟩ := (frameGraph_spec c frames orbit t x).mp ((aux w).mp hw)
      obtain ⟨z,hs,rfl⟩ := sound s x hf
      obtain ⟨u,hu,ht⟩ := (equiv s t).mp ho
      exact ⟨u,ht,congrArg point (unique s u z hu hs)⟩
    · rintro ⟨z,ht,rfl⟩
      obtain ⟨s,hs⟩ := localize z
      obtain ⟨u,hu,he⟩ := sound _ _ hs
      obtain rfl := inj he
      exact ⟨Fin.elim0,(aux _).mpr ((frameGraph_spec c frames orbit _ _).mpr
        ⟨s,hs,(equiv _ _).mpr ⟨_,hu,ht⟩⟩)⟩
  refine ⟨D,(correct _).mpr ((orbitSentence_spec c one valid orbit D _).mpr ?_)⟩
  unfold acceptable
  constructor
  · intro t x h
    obtain ⟨z,hz,_⟩ := (rel t x).mp h
    exact (exist t).mpr ⟨z,hz⟩
  · intro t x h
    obtain ⟨z,_,rfl⟩ := (rel t x).mp h
    exact (hb _).mpr (localize z)
  · intro t h
    obtain ⟨z,hz⟩ := (exist t).mp h
    exact ⟨_,(rel _ _).mpr ⟨z,hz,rfl⟩⟩
  · intro x h
    obtain ⟨s,hs⟩ := (hb x).mp h
    exact ⟨s,(rel _ _).mpr (sound _ _ hs)⟩
  · intro t x y hx hy
    obtain ⟨z,hz,rfl⟩ := (rel t x).mp hx
    obtain ⟨w,hw,rfl⟩ := (rel t y).mp hy
    exact congrArg point (unique _ _ _ hz hw)
  · intro t u x hx ho
    obtain ⟨z,hz,rfl⟩ := (rel t x).mp hx
    obtain ⟨w,hw,hu⟩ := (equiv _ _).mp ho
    exact (rel _ _).mpr ⟨w,hu,congrArg point (unique _ _ _ hw hz)⟩
  · intro t u x ht hu
    obtain ⟨z,hz,rfl⟩ := (rel t x).mp ht
    obtain ⟨w,hw,he⟩ := (rel u _).mp hu
    obtain rfl := inj he
    exact (equiv _ _).mpr ⟨_,hz,hw⟩
end Q473Plus.Effect.Atlas
