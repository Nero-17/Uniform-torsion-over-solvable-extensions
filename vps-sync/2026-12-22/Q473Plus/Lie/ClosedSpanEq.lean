import Q473Plus.Lie.PairPrimary
namespace Q473Plus.Lie
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module ℤ_[p] V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℤ_[p] V]
theorem closed_span_eq (L : Submodule ℤ_[p] V) (fg : L.FG) (S : Set V) (closed : IsClosed S)
    (zero : (0:V) ∈ S) (span : Submodule.span ℤ_[p] S = L)
    (pow : ∀ x ∈ S, ∀ n : ℕ, (p : ℤ_[p])^n • x ∈ S)
    (add : ∀ x ∈ S, ∀ y ∈ S, ∀ n : ℕ, y ∈ scaled (p : ℤ_[p]) n L →
      ∃ z ∈ S, z - (x+y) ∈ scaled (p : ℤ_[p]) (n+1) L) : S = (L : Set V) := by
  have sub : S ⊆ (L : Set V) := span ▸ Submodule.subset_span
  let A := scaled (p : ℤ_[p]) 1 L
  let ok := fun x : V => ∃ y ∈ S, x-y ∈ A
  have empty : ok 0 := ⟨0,zero,by simp⟩
  have plus (x y : V) (hx : ok x) (hy : ok y) : ok (x+y) := by
    obtain ⟨u,hu,du⟩ := hx
    obtain ⟨v,hv,dv⟩ := hy
    obtain ⟨w,hw,e⟩ := add u hu v hv 0 ⟨v,sub hv,by change (p : ℤ_[p])^0 • v = v; simp⟩
    exact ⟨w,hw,by convert A.sub_mem (A.add_mem du dv) e using 1; abel⟩
  have base (x : V) (hx : x ∈ L) : ok x := by
    rw [← span] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨x,hx,by simp⟩
    | zero => exact empty
    | add x y _ _ hx hy => exact plus x y hx hy
    | smul c x hx ih =>
      have nat (n : ℕ) : ok ((n : ℤ_[p]) • x) := by
        induction n with
        | zero => simpa using empty
        | succ n hn => simpa only [Nat.cast_succ,add_smul,one_smul] using plus _ _ hn ih
      let n := (PadicInt.toZMod c).val
      have diff : c - (n : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
        rw [RingHom.mem_ker,map_sub,map_natCast]
        exact sub_eq_zero.mpr (ZMod.natCast_zmod_val (PadicInt.toZMod c)).symm
      rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at diff
      obtain ⟨r,hr⟩ := diff
      obtain ⟨y,hy,e⟩ := nat n
      refine ⟨y,hy,?_⟩
      rw [← sub_add_sub_cancel (c • x) ((n : ℤ_[p]) • x) y,← sub_smul,hr,mul_smul]
      exact A.add_mem ⟨r • x,L.smul_mem r (span ▸ hx),by change (p : ℤ_[p])^1 • (r • x) = _; rw [pow_one]⟩ e
  apply Set.Subset.antisymm sub
  intro x hx
  have approx (n : ℕ) : ∃ y ∈ S, x-y ∈ scaled (p : ℤ_[p]) n L := by
    induction n with
    | zero => exact ⟨0,zero,x,hx,by change (p : ℤ_[p])^0 • x = x-0; simp⟩
    | succ n ih =>
      obtain ⟨y,hy,t,ht,et⟩ := ih
      change (p : ℤ_[p])^n • t = x-y at et
      obtain ⟨u,hu,v,hv,ev⟩ := base t ht
      change (p : ℤ_[p])^1 • v = t-u at ev
      obtain ⟨z,hz,e⟩ := add y hy _ (pow u hu n) n ⟨u,sub hu,rfl⟩
      refine ⟨z,hz,?_⟩
      have d : x-(y+(p : ℤ_[p])^n • u) ∈ scaled (p : ℤ_[p]) (n+1) L := by
        refine ⟨v,hv,?_⟩
        change (p : ℤ_[p])^(n+1) • v = _
        rw [pow_add,mul_smul,ev,smul_sub,et]
        abel
      convert (scaled (p : ℤ_[p]) (n+1) L).sub_mem d e using 1
      abel
  let : CompactSpace L := isCompact_iff_compactSpace.mp (Submodule.isCompact_of_fg fg)
  let C := {u : ℤ_[p] × L | x - u.1 • u.2.val ∈ S}
  have cl : IsClosed C := closed.preimage (show Continuous (fun u : ℤ_[p] × L => x - u.1 • u.2.val) by fun_prop)
  have lim : Tendsto (fun n : ℕ => (p : ℤ_[p])^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simpa using (show ‖(p : ℚ_[p])‖ < 1 from Padic.norm_p_lt_one))
  have h := ((cl.isCompact.image continuous_fst).isClosed).mem_of_tendsto lim (by
    apply Eventually.of_forall
    intro n
    obtain ⟨y,hy,t,ht,et⟩ := approx n
    change (p : ℤ_[p])^n • t = x-y at et
    refine ⟨((p : ℤ_[p])^n,⟨t,ht⟩),?_,rfl⟩
    change x - (p : ℤ_[p])^n • t ∈ S
    rwa [et,sub_sub_cancel])
  obtain ⟨⟨a,t⟩,ha,eq⟩ := h
  change a = 0 at eq
  change x - a • t.val ∈ S at ha
  simpa [eq] using ha
end Q473Plus.Lie
