import Mathlib

open Set Bundle
open scoped unitInterval
namespace Q473Plus.Bundle2751
noncomputable section
set_option maxHeartbeats 2000000
variable {B E F : Type*} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace F]

private def Rect (a b c d : I) := Icc a b ×ˢ Icc c d

private theorem paste {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsClosed s) (ht : IsClosed t) {f g : X → E}
    (hf : ContinuousOn f s) (hg : ContinuousOn g t)
    (he : ∀ x ∈ s, x ∈ t → f x = g x) :
    ∃ u : X → E, ContinuousOn u (s ∪ t) ∧ EqOn u f s ∧ EqOn u g t := by
  classical
  let u := s.piecewise f g
  have hl : EqOn u f s := fun x hx => by simp [u, hx]
  have hr : EqOn u g t := by
    intro x hx
    by_cases h : x ∈ s
    · exact (hl h).trans (he x h hx)
    · simp [u, h]
  exact ⟨u, (hf.congr hl).union_of_isClosed (hg.congr hr) hs ht, hl, hr⟩

private def cut (x : ℝ) : I := ⟨max 0 (min 1 x), le_max_left _ _,
  max_le zero_le_one (min_le_left _ _)⟩

private lemma cut_coe (x : I) : cut x = x := by
  apply Subtype.ext
  exact (congrArg (max (0 : ℝ)) (min_eq_right x.property.2)).trans (max_eq_right x.property.1)

private lemma cut_cont : Continuous cut := by
  unfold cut
  fun_prop

private lemma cut_mem {c d : I} {x : ℝ} (hx : (c : ℝ) ≤ x) (hy : x ≤ d) :
    cut x ∈ Icc c d := by
  have h : (cut x : ℝ) = x := by
    change max 0 (min 1 x) = x
    rw [min_eq_right (hy.trans d.property.2), max_eq_right (c.property.1.trans hx)]
  change (c : ℝ) ≤ (cut x : ℝ) ∧ (cut x : ℝ) ≤ d
  rw [h]
  exact ⟨hx,hy⟩

variable (p : E → B) (H : C(I × I, B))

private theorem inChart {s : Set (I × I)} (e : Trivialization F p)
    (hs : ∀ z ∈ s, H z ∈ e.baseSet) (u : I × I → E)
    (hu : ContinuousOn u s) (hm : ∀ z ∈ s, p (u z) ∈ e.baseSet) :
    ∃ f : I × I → E, ContinuousOn f s ∧ (∀ z ∈ s, p (f z) = H z) ∧
      ∀ z ∈ s, p (u z) = H z → f z = u z := by
  refine ⟨fun z => e.toOpenPartialHomeomorph.symm (H z, (e (u z)).2), ?_, ?_, ?_⟩
  · have hc : ContinuousOn (fun z => e (u z)) s :=
      e.toOpenPartialHomeomorph.continuousOn.comp hu (fun z hz => e.mem_source.mpr (hm z hz))
    exact e.toOpenPartialHomeomorph.symm.continuousOn.comp
      (H.continuous.continuousOn.prodMk hc.snd) (fun z hz => e.mem_target.mpr (hs z hz))
  · exact fun z hz => e.proj_symm_apply' (hs z hz)
  · intro z hz h
    change e.toOpenPartialHomeomorph.symm (H z, (e (u z)).2) = u z
    have hq : (H z, (e (u z)).2) = e (u z) :=
      Prod.ext (h.symm.trans (e.coe_fst (e.mem_source.mpr (hm z hz))).symm) rfl
    rw [hq]
    exact e.toOpenPartialHomeomorph.left_inv (e.mem_source.mpr (hm z hz))

private theorem fill {a b c d : I} (hab : a ≤ b) (hcd : c ≤ d)
    (e : Trivialization F p) (he : ∀ z ∈ Rect a b c d, H z ∈ e.baseSet)
    (v : I → E) (hv : Continuous v) (vp : ∀ y, p (v y) = H (a,y))
    (w : I → E) (hw : ContinuousOn w (Icc a b)) (wp : ∀ x ∈ Icc a b, p (w x) = H (x,c))
    (join : w a = v c) :
    ∃ f : I × I → E, ContinuousOn f (Rect a b c d) ∧
      (∀ z ∈ Rect a b c d, p (f z) = H z) ∧
      (∀ y ∈ Icc c d, f (a,y) = v y) ∧ ∀ x ∈ Icc a b, f (x,c) = w x := by
  let X := fun z : I × I => (z.1 : ℝ) - a
  let Y := fun z : I × I => (z.2 : ℝ) - c
  have cx : Continuous X := by unfold X; fun_prop
  have cy : Continuous Y := by unfold Y; fun_prop
  let s := Rect a b c d ∩ {z | X z ≤ Y z}
  let t := Rect a b c d ∩ {z | Y z ≤ X z}
  let l := fun z : I × I => cut ((z.2 : ℝ) - X z)
  let r := fun z : I × I => cut ((z.1 : ℝ) - Y z)
  have ml : MapsTo l s (Icc c d) := by
    rintro ⟨x,y⟩ ⟨⟨⟨hx,_⟩,⟨_,hy⟩⟩,h⟩
    change (a : ℝ) ≤ x at hx
    change (y : ℝ) ≤ d at hy
    change (x : ℝ) - a ≤ (y : ℝ) - c at h
    change cut ((y : ℝ) - ((x : ℝ) - a)) ∈ Icc c d
    apply cut_mem <;> linarith
  have mr : MapsTo r t (Icc a b) := by
    rintro ⟨x,y⟩ ⟨⟨⟨_,hx⟩,⟨hy,_⟩⟩,h⟩
    change (x : ℝ) ≤ b at hx
    change (c : ℝ) ≤ y at hy
    change (y : ℝ) - c ≤ (x : ℝ) - a at h
    change cut ((x : ℝ) - ((y : ℝ) - c)) ∈ Icc a b
    apply cut_mem <;> linarith
  have cl : Continuous l := cut_cont.comp ((continuous_subtype_val.comp continuous_snd).sub cx)
  have cr : Continuous r := cut_cont.comp ((continuous_subtype_val.comp continuous_fst).sub cy)
  have closed : IsClosed (Rect a b c d) := isClosed_Icc.prod isClosed_Icc
  have eq : ∀ z ∈ s, z ∈ t → (v ∘ l) z = (w ∘ r) z := by
    intro z hs ht
    have h : X z = Y z := le_antisymm hs.2 ht.2
    change v (cut ((z.2 : ℝ) - X z)) = w (cut ((z.1 : ℝ) - Y z))
    rw [show (z.2 : ℝ) - X z = c by unfold Y at h; linarith,
        show (z.1 : ℝ) - Y z = a by unfold X at h; linarith, cut_coe, cut_coe, join]
  obtain ⟨u,hu,ul,ur⟩ := paste (closed.inter (isClosed_le cx cy))
    (closed.inter (isClosed_le cy cx)) (hv.comp cl).continuousOn (hw.comp cr.continuousOn mr) eq
  have sub : Rect a b c d ⊆ s ∪ t := by
    intro z hz
    exact (le_total (X z) (Y z)).imp (fun h => ⟨hz,h⟩) (fun h => ⟨hz,h⟩)
  have hm : ∀ z ∈ Rect a b c d, p (u z) ∈ e.baseSet := by
    intro z hz
    rcases sub hz with hs | ht
    · rw [ul hs, Function.comp_apply, vp]
      exact he _ ⟨⟨le_rfl,hab⟩,ml hs⟩
    · rw [ur ht, Function.comp_apply, wp _ (mr ht)]
      exact he _ ⟨mr ht,⟨le_rfl,hcd⟩⟩
  obtain ⟨f,hf,fp,fu⟩ := inChart p H e he u (hu.mono sub) hm
  refine ⟨f,hf,fp,?_,?_⟩
  · intro y hy
    have hs : (a,y) ∈ s := ⟨⟨⟨le_rfl,hab⟩,hy⟩, by
      change (a : ℝ) - a ≤ (y : ℝ) - c
      rw [sub_self]; exact sub_nonneg.mpr hy.1⟩
    have h : u (a,y) = v y := (ul hs).trans (by simp [l,X,cut_coe])
    exact (fu _ hs.1 (by rw [h,vp])).trans h
  · intro x hx
    have ht : (x,c) ∈ t := ⟨⟨hx,⟨le_rfl,hcd⟩⟩, by
      change (c : ℝ) - c ≤ (x : ℝ) - a
      rw [sub_self]; exact sub_nonneg.mpr hx.1⟩
    have h : u (x,c) = w x := (ur ht).trans (by simp [r,Y,cut_coe])
    exact (fu _ ht.1 (by rw [h,wp x hx])).trans h

private theorem strip {a b : I} (hab : a ≤ b)
    (t : ℕ → I) (t0 : t 0 = 0) (tm : Monotone t)
    (t1 : ∃ n, ∀ m ≥ n, t m = 1)
    (cell : ∀ m, ∃ e : Trivialization F p,
      ∀ z ∈ Rect a b (t m) (t (m+1)), H z ∈ e.baseSet)
    (v : I → E) (hv : Continuous v) (vp : ∀ y, p (v y) = H (a,y)) :
    ∃ f : I × I → E, ContinuousOn f (Rect a b 0 1) ∧
      (∀ z ∈ Rect a b 0 1, p (f z) = H z) ∧ ∀ y, f (a,y) = v y := by
  have step : ∀ m : ℕ, ∃ f : I × I → E, ContinuousOn f (Rect a b 0 (t (m+1))) ∧
      (∀ z ∈ Rect a b 0 (t (m+1)), p (f z) = H z) ∧
      ∀ y ∈ Icc 0 (t (m+1)), f (a,y) = v y := by
    intro m
    induction m with
    | zero =>
      obtain ⟨e,he⟩ := cell 0
      rw [t0] at he
      obtain ⟨f,hf,fp,fe⟩ := inChart p H e he (fun z => v z.2)
        (hv.comp continuous_snd).continuousOn (fun z hz => by
          rw [vp]; exact he _ ⟨⟨le_rfl,hab⟩,hz.2⟩)
      exact ⟨f,hf,fp,fun y hy => fe (a,y) ⟨⟨le_rfl,hab⟩,hy⟩ (vp y)⟩
    | succ m ih =>
      obtain ⟨f,hf,fp,fv⟩ := ih
      obtain ⟨e,he⟩ := cell (m+1)
      let c := t (m+1)
      let d := t (m+1+1)
      have hc : c ∈ Icc (0 : I) c := ⟨bot_le,le_rfl⟩
      have cd : c ≤ d := tm (Nat.le_succ _)
      have hw : ContinuousOn (fun x : I => f (x,c)) (Icc a b) :=
        hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hc⟩)
      obtain ⟨g,hg,gp,gv,gw⟩ := fill p H hab cd e he v hv vp
        (fun x => f (x,c)) hw (fun x hx => fp _ ⟨hx,hc⟩) (fv _ hc)
      have eq : ∀ z ∈ Rect a b 0 c, z ∈ Rect a b c d → f z = g z := by
        rintro ⟨x,y⟩ hx hy
        have h : y = c := le_antisymm hx.2.2 hy.2.1
        subst y
        exact (gw x hx.1).symm
      obtain ⟨u,hu,uf,ug⟩ := paste (isClosed_Icc.prod isClosed_Icc)
        (isClosed_Icc.prod isClosed_Icc) hf hg eq
      have sub : Rect a b 0 d ⊆ Rect a b 0 c ∪ Rect a b c d := by
        intro z hz
        exact (le_total z.2 c).imp (fun h => ⟨hz.1,hz.2.1,h⟩) (fun h => ⟨hz.1,h,hz.2.2⟩)
      refine ⟨u,hu.mono sub,?_,?_⟩
      · intro z hz
        rcases sub hz with h | h
        · rw [uf h]; exact fp _ h
        · rw [ug h]; exact gp _ h
      · intro y hy
        rcases sub (show (a,y) ∈ Rect a b 0 d from ⟨⟨le_rfl,hab⟩,hy⟩) with h | h
        · exact (uf h).trans (fv _ h.2)
        · exact (ug h).trans (gv _ h.2)
  obtain ⟨n,hn⟩ := t1
  have hs := step n
  rw [hn _ (Nat.le_succ n)] at hs
  obtain ⟨f,hf,fp,fv⟩ := hs
  exact ⟨f,hf,fp,fun y => fv _ ⟨bot_le,le_top⟩⟩

theorem squareLift (charts : ∀ b : B, ∃ e : Trivialization F p, b ∈ e.baseSet)
    (γ : C(I,E)) (hγ : ∀ y, p (γ y) = H (0,y)) :
    ∃ L : C(I × I,E), (∀ y, L (0,y) = γ y) ∧ ∀ z, p (L z) = H z := by
  choose e he using charts
  let U : B → Set (I × I) := fun b => H ⁻¹' (e b).baseSet
  have ho : ∀ b, IsOpen (U b) := fun b => (e b).open_baseSet.preimage H.continuous
  have hc : univ ⊆ ⋃ b, U b := fun z _ => mem_iUnion.mpr ⟨H z,he _⟩
  obtain ⟨t,t0,tm,t1,grid⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self ho hc
  have step : ∀ n, ∃ f : I × I → E, ContinuousOn f (Rect 0 (t n) 0 1) ∧
      (∀ z ∈ Rect 0 (t n) 0 1, p (f z) = H z) ∧ ∀ y, f (0,y) = γ y := by
    intro n
    induction n with
    | zero =>
      rw [t0]
      refine ⟨fun z => γ z.2, (γ.continuous.comp continuous_snd).continuousOn,?_,fun _ => rfl⟩
      rintro ⟨x,y⟩ h
      have h0 : x = 0 := le_antisymm h.1.2 h.1.1
      subst x
      exact hγ y
    | succ n ih =>
      obtain ⟨f,hf,fp,fv⟩ := ih
      let a := t n
      let b := t (n+1)
      have ha : a ∈ Icc (0 : I) a := ⟨bot_le,le_rfl⟩
      have ab : a ≤ b := tm (Nat.le_succ _)
      have hv : Continuous (fun y : I => f (a,y)) := by
        apply continuousOn_univ.mp
        exact hf.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y _ => ⟨ha,bot_le,le_top⟩)
      have cell : ∀ m, ∃ j : Trivialization F p,
          ∀ z ∈ Rect a b (t m) (t (m+1)), H z ∈ j.baseSet := by
        intro m
        obtain ⟨i,hi⟩ := grid n m
        exact ⟨e i,fun _ hz => hi hz⟩
      obtain ⟨g,hg,gp,gv⟩ := strip p H ab t t0 tm t1 cell (fun y => f (a,y)) hv
        (fun y => fp (a,y) ⟨ha,bot_le,le_top⟩)
      have eq : ∀ z ∈ Rect 0 a 0 1, z ∈ Rect a b 0 1 → f z = g z := by
        rintro ⟨x,y⟩ hx hy
        have h : x = a := le_antisymm hx.1.2 hy.1.1
        subst x
        exact (gv y).symm
      obtain ⟨u,hu,uf,ug⟩ := paste (isClosed_Icc.prod isClosed_Icc)
        (isClosed_Icc.prod isClosed_Icc) hf hg eq
      have sub : Rect 0 b 0 1 ⊆ Rect 0 a 0 1 ∪ Rect a b 0 1 := by
        intro z hz
        exact (le_total z.1 a).imp (fun h => ⟨⟨hz.1.1,h⟩,hz.2⟩) (fun h => ⟨⟨h,hz.1.2⟩,hz.2⟩)
      refine ⟨u,hu.mono sub,?_,fun y =>
        (uf (show (0,y) ∈ Rect 0 a 0 1 from ⟨⟨le_rfl,bot_le⟩,bot_le,le_top⟩)).trans (fv y)⟩
      intro z hz
      rcases sub hz with h | h
      · rw [uf h]; exact fp _ h
      · rw [ug h]; exact gp _ h
  obtain ⟨n,hn⟩ := t1
  have hs := step n
  rw [hn n le_rfl] at hs
  obtain ⟨f,hf,fp,fv⟩ := hs
  have all : ∀ z : I × I, z ∈ Rect 0 1 0 1 := fun z =>
    ⟨⟨bot_le,le_top⟩,bot_le,le_top⟩
  exact ⟨⟨f,continuousOn_univ.mp (hf.mono (fun z _ => all z))⟩,fv,fun z => fp z (all z)⟩

end
end Q473Plus.Bundle2751
