import Q473Plus.Effect.ComputedCorners
namespace Q473Plus.Effect.RankTables

open Matrix CornerTransport MulOpposite

universe u
variable {R : Type u} [Ring R] {k r : ℕ}

def uniformMultiplier (rankCap operatorCap discCap : ℕ) : ℕ :=
  (Finset.range (rankCap+1)).sup fun s =>
    (Finset.range (operatorCap+1)).sup fun m =>
      (Finset.range discCap).sup fun d =>
        ActionLists.multiplier (blocks s m (d+1) s)

theorem multiplier_le_uniform {rankCap operatorCap discCap m d : ℕ} [NeZero d]
    (hs : k ≤ rankCap) (hm : m ≤ operatorCap) (hd : d ≤ discCap) :
    ActionLists.multiplier (blocks k m d k) ≤ uniformMultiplier rankCap operatorCap discCap := by
  cases d with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ d =>
    unfold uniformMultiplier
    apply Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))
    apply Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    exact Finset.le_sup (f := fun a => ActionLists.multiplier (blocks k m (a+1) k))
      (Finset.mem_range.mpr (show d < discCap from hd))

theorem attained_multiplier (a b c : ℕ) (hc : 0 < c) :
    ∃ k m d : ℕ, ∃ _ : NeZero d, k ≤ a ∧ m ≤ b ∧ d ≤ c ∧
      uniformMultiplier a b c = ActionLists.multiplier (blocks k m d k) := by
  unfold uniformMultiplier
  obtain ⟨k,hk,eqk⟩ := Finset.exists_mem_eq_sup (Finset.range (a+1))
    (Finset.nonempty_range_iff.mpr (by omega)) (fun s =>
      (Finset.range (b+1)).sup fun m => (Finset.range c).sup fun d =>
        ActionLists.multiplier (blocks s m (d+1) s))
  obtain ⟨m,hm,eqm⟩ := Finset.exists_mem_eq_sup (Finset.range (b+1))
    (Finset.nonempty_range_iff.mpr (by omega)) (fun m =>
      (Finset.range c).sup fun d => ActionLists.multiplier (blocks k m (d+1) k))
  obtain ⟨d,hd,eqd⟩ := Finset.exists_mem_eq_sup (Finset.range c)
    (Finset.nonempty_range_iff.mpr hc.ne') (fun d => ActionLists.multiplier (blocks k m (d+1) k))
  exact ⟨k,m,d+1,inferInstance,Nat.le_of_lt_succ (Finset.mem_range.mp hk),
    Nat.le_of_lt_succ (Finset.mem_range.mp hm),Finset.mem_range.mp hd,eqk.trans (eqm.trans eqd)⟩

theorem multiplier_power (a b c g : ℕ) (hc : 0 < c) :
    0 < uniformMultiplier a b c ∧
    uniformMultiplier a b c ^ (2*g) ≤ uniformDegree a b c g := by
  obtain ⟨s,m,d,nd,hs,hm,hd,eq⟩ := attained_multiplier a b c hc
  rw [eq]
  exact ⟨ActionLists.multiplier_pos _,degree_le_uniform hs hm hd⟩

theorem computed_bounded_corners {T : Type} [Ring T]
    (D : Coordinates (1 : T) k) (Δ : ℕ) [NeZero Δ]
    (hd : (TraceDual.gram (op ∘ basisElement D) (oppositeTrace D)).det.natAbs = Δ)
    {a b c : ℕ} (hs : k ≤ a) (hm : tableBound (regularCoefficients D) ≤ b)
    (hc : Δ ≤ c) (estimate : ∀ s, EuclideanVolumeEstimate k s) :
    Q473.ModelBridge.BoundedCorners T (uniformMultiplier a b c) := by
  rintro e ⟨n, hn, x, y, h⟩
  have hf : (1-e) * (1-e) = 1-e := by
    rw [mul_sub, mul_one, sub_mul, one_mul, h.idem, sub_self, sub_zero]
  obtain ⟨m,u,v,hm',bound,hu,hv,hl,hr⟩ := ideal_degree_pair h.idem hf D Δ hd estimate
    x y n hn h.forward (by rw [nsmul_eq_mul, h.left]) h.backward (by rw [nsmul_eq_mul,h.right])
  exact ⟨m,bound.trans (multiplier_le_uniform hs hm hc),hm',u,v,h.idem,hu,hv,
    by rw [hl,nsmul_eq_mul],by rw [hr,nsmul_eq_mul]⟩

end Q473Plus.Effect.RankTables
