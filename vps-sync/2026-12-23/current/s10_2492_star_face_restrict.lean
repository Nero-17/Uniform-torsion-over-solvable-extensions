import Mathlib

namespace Q473.StarFace2492
variable {I : Type*} {A : Set I} {v x y : I → ℚ} {i : I} {t : ℚ}

def Rep (v x : I → ℚ) (i : I) (t : ℚ) (y : I → ℚ) : Prop :=
  0 ≤ t ∧ (∀ k, 0 ≤ y k) ∧ y i = 0 ∧ ∀ k, x k = t * v k + y k

def Chart (v : I → ℚ) (i : I) : Set (I → ℚ) := {x | ∃ t y, Rep v x i t y}
def Face (A : Set I) : Set (I → ℚ) :=
  {x | (∀ k, 0 ≤ x k) ∧ ∀ k, k ∉ A → x k = 0}
def S (v : I → ℚ) : Set I := {k | 0 < v k}
def res (A : Set I) (x : I → ℚ) : A → ℚ := fun k => x k.val
noncomputable def ext0 (A : Set I) (z : A → ℚ) (k : I) : ℚ := by
  classical
  exact if h : k ∈ A then z ⟨k,h⟩ else 0

@[simp] theorem res_ext (z : A → ℚ) : res A (ext0 A z) = z := by
  funext k
  simp [res, ext0, k.property]

theorem ext_res (h : ∀ k, k ∉ A → x k = 0) : ext0 A (res A x) = x := by
  funext k
  by_cases hk : k ∈ A
  · simp [ext0, res, hk]
  · simp [ext0, hk, h k hk]

theorem off (hv : ∀ k, 0 ≤ v k) (hs : S v ⊆ A) (k : I) (hk : k ∉ A) :
    v k = 0 := le_antisymm (le_of_not_gt fun hp => hk (hs hp)) (hv k)

theorem restrict_rep (a : A) (h : Rep v x a.val t y) :
    Rep (res A v) (res A x) a t (res A y) :=
  ⟨h.1, fun k => h.2.1 k.val, h.2.2.1, fun k => h.2.2.2 k.val⟩

theorem residual_face (hv : ∀ k, 0 ≤ v k) (hs : S v ⊆ A) (hx : x ∈ Face A)
    (h : Rep v x i t y) : y ∈ Face A := by
  refine ⟨h.2.1, fun k hk => ?_⟩
  simpa [hx.2 k hk, off hv hs k hk] using (h.2.2.2 k).symm

theorem extend_rep (a : A) {u z w : A → ℚ} (h : Rep u z a t w) :
    Rep (ext0 A u) (ext0 A z) a.val t (ext0 A w) := by
  refine ⟨h.1, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k ∈ A
    · simpa [ext0, hk] using h.2.1 ⟨k,hk⟩
    · simp [ext0, hk]
  · simpa [ext0, a.property] using h.2.2.1
  · intro k
    by_cases hk : k ∈ A
    · simpa [ext0, hk] using h.2.2.2 ⟨k,hk⟩
    · simp [ext0, hk]

theorem rep_face_iff (hv : ∀ k, 0 ≤ v k) (hs : S v ⊆ A)
    (hx : x ∈ Face A) (a : A) :
    Rep v x a.val t y ↔ y ∈ Face A ∧ Rep (res A v) (res A x) a t (res A y) := by
  constructor
  · intro h
    exact ⟨residual_face hv hs hx h, restrict_rep a h⟩
  · rintro ⟨hy,h⟩
    have g := extend_rep a h
    rw [ext_res (off hv hs), ext_res hx.2, ext_res hy.2] at g
    exact g

theorem face_chart (hv : ∀ k, 0 ≤ v k) (hs : S v ⊆ A) (a : A) :
    Chart v a.val ∩ Face A = {z ∈ Face A | res A z ∈ Chart (res A v) a} := by
  ext z
  constructor
  · rintro ⟨⟨s,w,h⟩, hz⟩
    exact ⟨hz, s, res A w, restrict_rep a h⟩
  · rintro ⟨hz,s,w,h⟩
    have g := extend_rep a h
    rw [ext_res (off hv hs), ext_res hz.2] at g
    exact ⟨⟨s,ext0 A w,g⟩,hz⟩

theorem cover [Finite I] (hv : ∀ k, 0 ≤ v k) (hn : v ≠ 0) (hx : x ∈ Face A) :
    ∃ i ∈ S v, x ∈ Chart v i ∩ Face A := by
  classical
  letI := Fintype.ofFinite I
  let s := Finset.univ.filter fun k => 0 < v k
  have ne : s.Nonempty := by
    by_contra h
    apply hn
    funext k
    exact le_antisymm (le_of_not_gt fun hp =>
      h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩) (hv k)
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image s (fun k => x k / v k) ne
  have hp := (Finset.mem_filter.mp hj).2
  refine ⟨j,hp,⟨x j / v j, fun k => x k - x j / v j * v k,
    div_nonneg (hx.1 j) hp.le, ?_, ?_, ?_⟩,hx⟩
  · intro k
    apply sub_nonneg.mpr
    rcases (hv k).eq_or_lt with e | hk
    · rw [← e, mul_zero]
      exact hx.1 k
    · exact (le_div_iff₀ hk).mp (hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))
  · simp [div_mul_cancel₀ _ hp.ne']
  · intro k
    ring

theorem subtype_cover [Finite I] (hv : ∀ k, 0 ≤ v k) (hn : v ≠ 0)
    (hs : S v ⊆ A) (hx : x ∈ Face A) :
    ∃ a : A, 0 < res A v a ∧ res A x ∈ Chart (res A v) a := by
  obtain ⟨j,hj,⟨s,w,h⟩,_⟩ := cover hv hn hx
  exact ⟨⟨j,hs hj⟩,hj,s,res A w,restrict_rep ⟨j,hs hj⟩ h⟩

theorem forced_zero (hs : ¬ S v ⊆ A) (hx : x ∈ Face A) (h : Rep v x i t y) :
    t = 0 := by
  obtain ⟨j,hj,hout⟩ := Set.not_subset.mp hs
  have he := h.2.2.2 j
  rw [hx.2 j hout] at he
  exact le_antisymm (le_of_not_gt fun ht =>
    (add_pos_of_pos_of_nonneg (mul_pos ht (show 0 < v j from hj)) (h.2.1 j)).ne he) h.1

theorem cut (hs : ¬ S v ⊆ A) (j : I) :
    Chart v j ∩ Face A = {z ∈ Face A | z j = 0} := by
  ext z
  constructor
  · rintro ⟨⟨s,w,h⟩,hz⟩
    exact ⟨hz, by simpa [forced_zero hs hz h, h.2.2.1] using h.2.2.2 j⟩
  · rintro ⟨hz,hj⟩
    exact ⟨⟨0,z,le_rfl,hz.1,hj,fun k => by simp⟩,hz⟩

theorem full (hi : i ∉ A) : Chart v i ∩ Face A = Face A := by
  apply Set.inter_eq_self_of_subset_right
  intro z hz
  exact ⟨0,z,le_rfl,hz.1,hz.2 i hi,fun k => by simp⟩

theorem exists_full (hs : ¬ S v ⊆ A) :
    ∃ j ∈ S v, j ∉ A ∧ Chart v j ∩ Face A = Face A := by
  obtain ⟨j,hj,hout⟩ := Set.not_subset.mp hs
  exact ⟨j,hj,hout,full hout⟩

end Q473.StarFace2492
