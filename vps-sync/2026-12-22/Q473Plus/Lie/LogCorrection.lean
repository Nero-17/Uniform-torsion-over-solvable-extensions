import Q473Plus.Lie.FastCheck
namespace Q473Plus.Lie
open Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {V I : Type} [AddCommGroup V] [Module ℤ_[p] V]
    [Module.IsTorsionFree ℤ_[p] V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [T2Space V] [ContinuousSMul ℤ_[p] V]
set_option maxHeartbeats 1200000
theorem log_correction
    (b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (L : Submodule ℤ_[p] V) (fg : L.FG)
    (jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
    (alt : ∀ x, b x x = 0)
    (power : ∀ x ∈ L, ∀ y ∈ L, b x y ∈ scaled (p : ℤ_[p]) 12 L)
    (n : ℕ) (x y z t : V) (hx : x ∈ L) (hy : y ∈ scaled (p : ℤ_[p]) n L)
    (half : (2 : ℤ_[p]) • t = b x y) (f : I → V)
    (sum : HasSum f (z - t)) (words : ∀ i, higherWord b p (Submodule.span ℤ_[p] {x,y}) 0 (f i)) :
    z ∈ scaled (p : ℤ_[p]) (n+1) L := by
  let P := scaled (p : ℤ_[p]) n L
  let M := Submodule.span ℤ_[p] {x} ⊔ P
  have mf : M.FG := (Submodule.fg_span_singleton x).sup (fg.map _)
  have pl : P ≤ L := by
    rintro _ ⟨w,hw,rfl⟩
    exact L.smul_mem _ hw
  have ml : M ≤ L := sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) pl
  have pm : P ≤ M := le_sup_right
  have cross (u : V) (hu : u ∈ L) (v : V) (hv : v ∈ P) :
      b u v ∈ scaled (p : ℤ_[p]) 12 P ∧ b v u ∈ scaled (p : ℤ_[p]) 12 P := by
    obtain ⟨w,hw,rfl⟩ := hv
    change b u ((p : ℤ_[p])^n • w) ∈ _ ∧ b ((p : ℤ_[p])^n • w) u ∈ _
    rw [map_smul,map_smul b,LinearMap.smul_apply]
    have lift (a : V) (h : a ∈ scaled (p : ℤ_[p]) 12 L) :
        (p : ℤ_[p])^n • a ∈ scaled (p : ℤ_[p]) 12 P := by
      obtain ⟨r,hr,rfl⟩ := h
      exact ⟨_,⟨r,hr,rfl⟩,smul_comm ((p : ℤ_[p])^12) ((p : ℤ_[p])^n) r⟩
    exact ⟨lift _ (power u hu w hw),lift _ (power w hw u hu)⟩
  have comm (u : V) (hu : u ∈ M) (v : V) (hv : v ∈ M) : b u v ∈ scaled (p : ℤ_[p]) 12 P := by
    obtain ⟨a,ha,c,hc,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp ha
    subst a
    rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply]
    apply Submodule.add_mem _ _ (cross _ (ml hv) _ hc).2
    apply Submodule.smul_mem
    obtain ⟨a,ha,d,hd,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp ha
    subst a
    rw [map_add,map_smul,alt,smul_zero,zero_add]
    exact (cross _ hx _ hd).1
  have strong : ∀ u ∈ M, ∀ v ∈ M, b u v ∈ scaled (p : ℤ_[p]) 12 M :=
    fun u hu v hv => Submodule.map_mono pm (comm u hu v hv)
  have sub : layer b M 1 ≤ P := by
    rw [layer]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,c,hc,rfl⟩
    obtain ⟨r,hr,e⟩ := comm a ha c hc
    exact e ▸ P.smul_mem ((p : ℤ_[p])^12) hr
  have inject (k : ℕ) : Function.Injective fun v : V => (p : ℤ_[p])^k • v :=
    smul_right_injective V (pow_ne_zero _ (NeZero.ne _))
  have ff : (layer b M 1).FG := by
    have h := Submodule.FG.map₂ b mf mf
    rw [Submodule.map₂_eq_span_image2] at h
    exact h
  have ff2 : (scaled (p : ℤ_[p]) 1 (layer b M 1)).FG := ff.map _
  have xm : x ∈ M := (show Submodule.span ℤ_[p] {x} ≤ M from le_sup_left)
    (Submodule.subset_span (Set.mem_singleton _))
  have err := wordSeries b p M jac strong padicFactor inject 0 f _
    (Submodule.isCompact_of_fg ff2).isClosed sum (fun i => pair_word xm (pm hy) (words i))
  have ht : t ∈ scaled (p : ℤ_[p]) 1 P := by
    obtain ⟨u,hu⟩ := padicFactor (p := p) 2 (by decide)
    apply cancel_denominator (p : ℤ_[p]) _ u hu (inject _)
    have cost := (multiplicity_le_nat_log (p := p) 2).trans (Nat.log_le_self p 2)
    rw [Nat.cast_ofNat,half]
    exact scaled_anti _ _ (by omega) (cross _ hx _ hy).1
  have hz : z ∈ scaled (p : ℤ_[p]) 1 P :=
    ((scaled (p : ℤ_[p]) 1 P).sub_mem_iff_left ht).mp (Submodule.map_mono sub err)
  obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩ := hz
  refine ⟨w,hw,?_⟩
  change (p : ℤ_[p])^(n+1) • w = (p : ℤ_[p])^1 • (p : ℤ_[p])^n • w
  rw [Nat.add_comm,pow_add,mul_smul]
end Q473Plus.Lie
