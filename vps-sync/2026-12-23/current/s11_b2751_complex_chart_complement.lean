import Mathlib
open Set Metric Filter Topology
open scoped unitInterval
noncomputable section
namespace Q473.CE74.Chart2751

def arc (a t : ℝ) : ℂ := (t : ℂ) + ((a*t*(1-t) : ℝ) : ℂ) * Complex.I

theorem detour (D : Set ℂ) (ho : IsOpen D) (hc : Convex ℝ D)
    (h0 : (0 : ℂ) ∈ D) (h1 : (1 : ℂ) ∈ D) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f D) (hne : f 0 ≠ 0) :
    ∃ p : Path (0 : ℂ) 1, ∀ t, p t ∈ D ∧ (p t = 1 ∨ f (p t) ≠ 0) := by
  let A : ℝ × ℝ → ℂ := fun p => arc p.1 p.2
  have ha : Continuous A := by unfold A arc; fun_prop
  have sub : ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ A ⁻¹' D := by
    rintro ⟨a,t⟩ ⟨h,ht⟩
    change a = 0 at h
    subst a
    have hm := hc h0 h1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simpa [A, arc, Complex.real_smul] using hm
  obtain ⟨u,v,uo,_,hu,hv,hs⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc (ho.preimage ha) sub
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp (uo.mem_nhds (hu (mem_singleton _)))
  let K := A '' (Icc (0 : ℝ) (r/2) ×ˢ Icc (0 : ℝ) 1)
  have compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image ha
  have subK : K ⊆ D := by
    rintro _ ⟨⟨a,t⟩,⟨ha,ht⟩,rfl⟩
    apply hs (a := (a,t))
    refine ⟨hrsub ?_, hv ht⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ha.1]
    exact ha.2.trans_lt (half_lt_self hr)
  have hz := (hf.mono subK)
  have hd : {z : ℂ | f z ≠ 0} ∈ codiscreteWithin D := by
    rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected hc.isPreconnected with h | h
    · exact (hne (h h0)).elim
    · exact h
  have finite := compact.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono subK hd)
  let slope : ℂ → ℝ := fun z => z.im / (z.re * (1-z.re))
  obtain ⟨a,ha0,ha1⟩ := (Set.Ioo_infinite (half_pos hr)).exists_notMem_finite (finite.image slope)
  refine ⟨⟨⟨fun t => arc a t, by unfold arc; fun_prop⟩, by simp [arc], by simp [arc]⟩, ?_⟩
  intro t
  change arc a t ∈ D ∧ (arc a t = 1 ∨ f (arc a t) ≠ 0)
  have hk : arc a t ∈ K := ⟨(a,t), ⟨⟨ha0.1.le,ha0.2.le⟩,t.property⟩,rfl⟩
  refine ⟨subK hk, ?_⟩
  by_cases h : (t : ℝ) = 1
  · left; simp [arc,h]
  right
  by_cases h' : (t : ℝ) = 0
  · simpa [arc,h'] using hne
  intro bad
  apply ha1
  refine ⟨arc a t, ⟨hk, fun h => h bad⟩, ?_⟩
  simp [slope,arc]
  field_simp [h', sub_ne_zero.mpr (Ne.symm h)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem lineAvoid (B G : Set E) (ho : IsOpen B) (hc : Convex ℝ B)
    (eqs : ∀ x ∈ B ∩ G, ∃ f : E → ℂ, AnalyticOnNhd ℂ f B ∧ f x ≠ 0 ∧
      ∀ z ∈ B, f z ≠ 0 → z ∈ G) (ne : (B ∩ G).Nonempty) : IsPathConnected (B ∩ G) := by
  obtain ⟨x,hx⟩ := ne
  refine ⟨x,hx,?_⟩
  intro y hy
  obtain ⟨f,hf,hne,good⟩ := eqs x hx
  let L : ℂ → E := fun z => x + z • (y-x)
  have hL : Continuous L := by unfold L; fun_prop
  have h0 : L 0 = x := by simp [L]
  have h1 : L 1 = y := by simp [L]
  have cv : Convex ℝ (L ⁻¹' B) := by
    intro u hu v hv a b ha hb hab
    change L _ ∈ B
    have aux : L (a • u + b • v) = a • L u + b • L v := by
      unfold L
      rw [add_smul, smul_assoc, smul_assoc, smul_add, smul_add]
      nth_rw 1 [← one_smul ℝ x]
      rw [← hab, add_smul]
      abel
    rw [aux]
    exact hc hu hv ha hb hab
  have an : AnalyticOnNhd ℂ (f ∘ L) (L ⁻¹' B) := by
    intro z hz
    exact (hf (L z) hz).comp (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  obtain ⟨p,hp⟩ := detour _ (ho.preimage hL) cv (by simpa [h0] using hx.1 : L 0 ∈ B)
    (by simpa [h1] using hy.1 : L 1 ∈ B) _ an (by simpa [h0] using hne)
  refine ⟨⟨⟨fun t => L (p t),hL.comp p.continuous⟩,by simp [h0],by simp [h1]⟩,?_⟩
  intro t
  change L (p t) ∈ B ∩ G
  refine ⟨(hp t).1,?_⟩
  rcases (hp t).2 with ht | ht
  · rw [ht,h1]; exact hy.2
  · exact good _ (hp t).1 ht

variable {X : Type*} [TopologicalSpace X]

theorem charts (U : Set X) (dense : Dense U)
    (localEquations : ∀ x : X, ∃ e : OpenPartialHomeomorph X E, x ∈ e.source ∧
      ∀ z ∈ e.target ∩ (e.symm ⁻¹' U), ∃ f : E → ℂ, AnalyticOnNhd ℂ f e.target ∧
        f z ≠ 0 ∧ ∀ w ∈ e.target, f w ≠ 0 → e.symm w ∈ U)
    (x : X) (N : Set X) (ho : IsOpen N) (hx : x ∈ N) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧ SimplyConnectedSpace V ∧ IsPathConnected (V ∩ U) := by
  obtain ⟨e,he,eqs⟩ := localEquations x
  have hnh : e.target ∩ e.symm ⁻¹' N ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source he))
      ((e.symm.continuousAt (e.map_source he)).preimage_mem_nhds (ho.mem_nhds (by rwa [e.left_inv he])))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hnh
  let B := ball (e x) r
  have bt : B ⊆ e.target := fun _ h => (sub h).1
  let V := e.source ∩ e ⁻¹' B
  have vo : IsOpen V := e.isOpen_inter_preimage isOpen_ball
  have vm : x ∈ V := ⟨he,mem_ball_self hr⟩
  have vs : V ⊆ N := by
    intro y hy
    have hh : e.symm (e y) ∈ N := (sub hy.2).2
    rwa [e.left_inv hy.1] at hh
  let H : V ≃ₜ B :=
    { toFun := fun y => ⟨e y, y.property.2⟩
      invFun := fun z => ⟨e.symm z,e.map_target (bt z.property), by simpa [e.right_inv (bt z.property)] using z.property⟩
      left_inv := fun y => Subtype.ext (e.left_inv y.property.1)
      right_inv := fun z => Subtype.ext (e.right_inv (bt z.property))
      continuous_toFun := (e.continuousOn.comp_continuous continuous_subtype_val (fun y => y.property.1)).subtype_mk _
      continuous_invFun := (e.symm.continuousOn.comp_continuous continuous_subtype_val (fun z => bt z.property)).subtype_mk _ }
  letI : ContractibleSpace B := Metric.contractibleSpace_ball hr
  letI : ContractibleSpace V := H.contractibleSpace
  refine ⟨V,vo,vm,vs,inferInstance,?_⟩
  have ne : (B ∩ (e.symm ⁻¹' U)).Nonempty := by
    obtain ⟨y,hy,hu⟩ := dense.inter_open_nonempty V vo ⟨x,vm⟩
    exact ⟨e y,hy.2,by change e.symm (e y) ∈ U; rwa [e.left_inv hy.1]⟩
  have pc := lineAvoid B (e.symm ⁻¹' U) isOpen_ball (convex_ball _ _) (by
    intro z hz
    obtain ⟨f,hf,hn,hg⟩ := eqs z ⟨bt hz.1,hz.2⟩
    exact ⟨f,hf.mono bt,hn,fun w hw => hg w (bt hw)⟩) ne
  have im : e.symm '' (B ∩ (e.symm ⁻¹' U)) = V ∩ U := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,hu⟩,rfl⟩
      exact ⟨⟨e.map_target (bt hz), by change e (e.symm z) ∈ B; rwa [e.right_inv (bt hz)]⟩,hu⟩
    · rintro ⟨⟨hy,hb⟩,hu⟩
      exact ⟨e y,⟨hb,by change e.symm (e y) ∈ U; rwa [e.left_inv hy]⟩,e.left_inv hy⟩
  rw [← im]
  exact pc.image' (e.symm.continuousOn.mono (fun z hz => bt hz.1))

end Q473.CE74.Chart2751
