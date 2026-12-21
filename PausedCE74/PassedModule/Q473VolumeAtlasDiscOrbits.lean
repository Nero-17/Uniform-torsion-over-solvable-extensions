import Vol473DiscAtlas
import Vol473Card
import Vol473Disc
import Vol473RayJoin
import TowerPolyNormalized
open Filter Topology Module
namespace Q473Plus.Cad
private theorem atlas_cycle_inj {S : Type} (p : Equiv.Perm S) (a : S)
    (e : ℕ) (first : ∀ t, 0 < t → t < e → (p ^ t) a ≠ a)
    {i j : ℕ} (hi : i < e) (hj : j < e) (h : (p ^ i) a = (p ^ j) a) :
    i = j := by
  have aux : ∀ u v : ℕ, u < v → v < e → (p ^ u) a ≠ (p ^ v) a := by
    intro u v huv hv heq
    apply first (v-u) (by omega) (by omega)
    apply (p ^ u).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le huv.le, heq]
  exact le_antisymm (le_of_not_gt (fun lt => aux j i lt hi h.symm))
    (le_of_not_gt (fun lt => aux i j lt hj h))

theorem volume_atlas_disc_orbits {C D : Type} [Fintype C] [Fintype D]
    (σ : Equiv.Perm D) (e deg : C → ℕ) [∀ c, NeZero (e c)]
    (atlas : Vol473DiscAtlas σ e deg) :
    ∃ (center : D → Σ c, Fin (deg c))
      (disc : ∀ c (p : Fin (deg c)), Fin (e c) ≃ {s // center s = ⟨c,p⟩})
      (start : ∀ c, Fin (deg c) → D),
      (∀ c p j, (disc c p j).val = (σ ^ j.val) (start c p)) ∧
      ∀ c p, (σ ^ e c) (start c p) = start c p := by
  classical
  obtain ⟨b, a, label, u, ζ, primitive, joint, origin, punctured, stable, rotate, fiber⟩ :=
    atlas.data
  obtain ⟨ret, first, sep⟩ := CEVolume.discRotationData σ e deg a label u ζ
    primitive joint origin punctured stable rotate
  have size := CEVolume.discRotationCard σ e deg a label u ζ primitive joint origin
    punctured stable rotate (fun _ => b) fiber
  let f : (Σ q : Σ c, Fin (deg c), Fin (e q.1)) → D :=
    fun t => (σ ^ t.2.val) (a t.1.1 t.1.2)
  have inj : Function.Injective f := by
    rintro ⟨⟨x,k⟩,i⟩ ⟨⟨y,l⟩,j⟩ h
    change (σ ^ i.val) (a x k) = (σ ^ j.val) (a y l) at h
    obtain ⟨rfl, hk⟩ := Sigma.mk.inj (sep x y k l i j h)
    cases eq_of_heq hk
    have hij : i = j := Fin.ext (atlas_cycle_inj σ _ _ (first x k) i.isLt j.isLt h)
    cases hij
    rfl
  have bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, ?_⟩
    simpa [Fintype.card_sigma, Fintype.sum_sigma, Fintype.card_fin, Nat.mul_comm] using size
  have tag (q : Σ c, Fin (deg c)) (j : Fin (e q.1)) : label (f ⟨q,j⟩) = q := by
    obtain ⟨c,p⟩ := q
    suffices ∀ t : ℕ, label ((σ ^ t) (a c p)) = ⟨c,p⟩ from this j.val
    intro t
    induction t with
    | zero => simpa using origin c p
    | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, stable, ih]
  let g := fun (q : Σ c, Fin (deg c)) (j : Fin (e q.1)) =>
    (⟨f ⟨q,j⟩,tag q j⟩ : {s // label s = q})
  have good (q : Σ c, Fin (deg c)) : Function.Bijective (g q) := by
    constructor
    · intro i j h
      have h' : (Sigma.mk q i : Σ t : Σ c, Fin (deg c), Fin (e t.1)) = ⟨q,j⟩ :=
        inj (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj h').2
    · rintro ⟨s, hs⟩
      obtain ⟨⟨t,j⟩, rfl⟩ := bij.2 s
      have ht : t = q := (tag t j).symm.trans hs
      subst t
      exact ⟨j, Subtype.ext rfl⟩
  exact ⟨label, fun c p => Equiv.ofBijective (g ⟨c,p⟩) (good ⟨c,p⟩),
    a, fun _ _ _ => rfl, ret⟩

theorem volume_cut_upper_zero {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (r : ℕ) (q : Polynomial ℝ) (hq : q.natDegree ≤ r)
    (rank : ℕ → ℕ) (upper : ∀ᶠ k in atTop, (rank k : ℝ) ≤ q.eval (m k : ℝ)) :
    Tendsto (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      rank k) atTop (𝓝 0) := by
  have hd := Nat.lt_succ_of_le hq
  have h := tower_poly_normalized hm q (r+1) hd.le
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd] at h
  have hmul := h.const_mul ((r+1).factorial : ℝ)
  rw [mul_zero] at hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul ?_ ?_
  · filter_upwards with k
    positivity
  · filter_upwards [upper] with k hk
    exact (mul_le_mul_of_nonneg_left hk
      (show 0 ≤ ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) by positivity)).trans
        (by apply le_of_eq; ring)
#print axioms volume_atlas_disc_orbits
#print axioms volume_cut_upper_zero
end Q473Plus.Cad
