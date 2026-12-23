import Mathlib

open Set
open scoped unitInterval
namespace Q473.CE74.Loop2751

variable {X : Type*} [TopologicalSpace X]

private theorem inside {a b c : X} {V : Set X} {p : Path a b} {q : Path b c}
    (hp : ∀ t, p t ∈ V) (hq : ∀ t, q t ∈ V) : ∀ t, p.trans q t ∈ V := by
  apply range_subset_iff.mp
  rw [Path.trans_range]
  exact union_subset (range_subset_iff.mpr hp) (range_subset_iff.mpr hq)

private theorem compareIn {V : Set X} (hV : SimplyConnectedSpace V)
    {a b : X} (ha : a ∈ V) (hb : b ∈ V) (p q : Path a b)
    (hp : ∀ t, p t ∈ V) (hq : ∀ t, q t ∈ V) : p.Homotopic q := by
  let P : Path (⟨a, ha⟩ : V) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let Q : Path (⟨a, ha⟩ : V) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨q t, hq t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  letI := hV
  exact (SimplyConnectedSpace.paths_homotopic P Q).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))

/-- Subdivide a based loop, moving each new vertex in an arbitrarily small
overlap. Only the final short connector may leave the open during induction. -/
theorem avoid (U : Set X) (hU : IsOpen U)
    (charts : ∀ x : X, ∀ N : Set X, IsOpen N → x ∈ N →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧
        SimplyConnectedSpace V ∧ IsPathConnected (V ∩ U))
    {x : X} (hx : x ∈ U) :
    ∀ γ : Path x x, ∃ δ : Path x x, γ.Homotopic δ ∧ ∀ t, δ t ∈ U := by
  intro γ
  choose V vo vm vs sc pc using
    fun t : I => charts (γ t) univ isOpen_univ (mem_univ _)
  obtain ⟨t, ht, mono, ⟨M, hM⟩, cover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i : I => γ ⁻¹' V i)
      (fun i => (vo i).preimage γ.continuous)
      (fun i _ => mem_iUnion.mpr ⟨i, vm i⟩)
  let A : I → Prop := fun s => ∀ N : Set X, IsOpen N → γ s ∈ N →
    ∃ z ∈ U, ∃ p : Path (γ 0) z, ∃ r : Path z (γ s),
      (∀ i, p i ∈ U) ∧ (∀ i, r i ∈ N) ∧
      (p.trans r).Homotopic (γ.subpath 0 s)
  have all : ∀ n : ℕ, A (t n) := by
    intro n
    induction n with
    | zero =>
      rw [ht]
      intro N _ hn
      have h0 : γ 0 ∈ U := by rw [γ.source]; exact hx
      refine ⟨γ 0, h0, Path.refl _, Path.refl _, fun _ => h0, fun _ => hn, ?_⟩
      rw [Path.subpath_self]
      exact Path.Homotopic.trans_refl _
    | succ n ih =>
      intro N hn hN
      obtain ⟨j, hj⟩ := cover n
      have le := mono (Nat.le_succ n)
      have h0 : γ (t n) ∈ V j := hj ⟨le_rfl, le⟩
      have h1 : γ (t (n+1)) ∈ V j := hj ⟨le, le_rfl⟩
      obtain ⟨a, ha, p, r, hp, hr, he⟩ := ih (V j) (vo j) h0
      have haV : a ∈ V j := by simpa using hr 0
      obtain ⟨W, _, hw, sub, sw, pw⟩ :=
        charts _ _ ((vo j).inter hn) ⟨h1, hN⟩
      obtain ⟨b, hb⟩ := pw.nonempty
      obtain ⟨q, hq⟩ := (pc j).joinedIn a ⟨haV, ha⟩ b ⟨(sub hb.1).1, hb.2⟩
      letI := sw
      obtain ⟨l⟩ := PathConnectedSpace.joined (⟨b, hb.1⟩ : W) ⟨_, hw⟩
      let k : Path b (γ (t (n+1))) := l.map continuous_subtype_val
      have hk : ∀ i, k i ∈ V j ∩ N := fun i => sub (l i).property
      refine ⟨b, hb.2, p.trans q, k, inside hp (fun i => (hq i).2),
        fun i => (hk i).2, ?_⟩
      let d := γ.subpath (t n) (t (n+1))
      have hd : ∀ i, d i ∈ V j := by
        apply range_subset_iff.mp
        unfold d
        rw [Path.range_subpath_of_le _ _ _ le]
        exact image_subset_iff.mpr hj
      have eq := compareIn (sc j) haV h1 (q.trans k) (r.trans d)
        (inside (fun i => (hq i).1) (fun i => (hk i).1)) (inside hr hd)
      exact (Path.Homotopic.trans_assoc p q k).trans
        (((Path.Homotopic.refl p).hcomp eq).trans
          ((Path.Homotopic.trans_assoc p r d).symm.trans
            ((he.hcomp (Path.Homotopic.refl d)).trans
              (Path.Homotopic.subpath_trans_subpath γ 0 (t n) (t (n+1))))))
  have last := all M
  rw [hM M le_rfl] at last
  obtain ⟨_, _, p, r, hp, hr, he⟩ := last U hU (by rw [γ.target]; exact hx)
  rw [Path.subpath_zero_one] at he
  exact ⟨(p.trans r).cast γ.source.symm γ.target.symm,
    he.symm.pathCast γ.source.symm γ.target.symm, inside hp hr⟩

end Q473.CE74.Loop2751
