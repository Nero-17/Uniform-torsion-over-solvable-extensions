import LogsDerived

namespace Q473Plus.Lie.Grid.Model
open NormedSpace

theorem layer_corrections {p : ℕ} [Fact p.Prime] {V G : Type}
    [AddCommGroup V] [Module ℤ_[p] V] [Group G]
    (M : Submodule ℤ_[p] V) (X : G → V) (one : X 1 = 0)
    (first : ∀ x ∈ M, ∃ g : G, ∃ y ∈ M, x - X g = (p : ℤ_[p]) • y)
    (step : ∀ (k : ℕ) (g h : G), X g ∈ M → X h ∈ M →
      ∃ z ∈ M, X (g * h^(p^k)) - X g - (p : ℤ_[p])^k • X h =
        (p : ℤ_[p])^(k+1) • z) :
    ∀ x ∈ M, ∀ k : ℕ, ∃ g : G, ∃ y ∈ M, x - X g = (p : ℤ_[p])^k • y := by
  intro x hx k
  induction k with
  | zero => exact ⟨1,x,hx,by simp [one]⟩
  | succ k ih =>
    obtain ⟨g,y,hy,eg⟩ := ih
    obtain ⟨h,w,hw,eh⟩ := first y hy
    have mg : X g ∈ M := by
      rw [show X g = x - (p : ℤ_[p])^k • y by rw [← eg]; abel]
      exact M.sub_mem hx (M.smul_mem _ hy)
    have mh : X h ∈ M := by
      rw [show X h = y - (p : ℤ_[p]) • w by rw [← eh]; abel]
      exact M.sub_mem hy (M.smul_mem _ hw)
    obtain ⟨z,hz,e⟩ := step k g h mg mh
    refine ⟨g * h^(p^k),w-z,M.sub_mem hw hz,?_⟩
    rw [smul_sub, ← e, pow_succ, mul_smul, ← eh, smul_sub, ← eg]
    abel

theorem layer_first_of_span {p : ℕ} [Fact p.Prime] {V G : Type}
    [AddCommGroup V] [Module ℤ_[p] V] [Group G]
    (M : Submodule ℤ_[p] V) (X : G → V) (one : X 1 = 0)
    (span : Submodule.span ℤ_[p] (Set.range X) = M)
    (add : ∀ g h, ∃ z ∈ M, X (g*h) - (X g + X h) = (p : ℤ_[p]) • z) :
    ∀ x ∈ M, ∃ g : G, ∃ y ∈ M, x - X g = (p : ℤ_[p]) • y := by
  let P := fun x : V => ∃ g : G, ∃ y ∈ M, x - X g = (p : ℤ_[p]) • y
  have zero : P 0 := ⟨1,0,M.zero_mem,by simp [one]⟩
  have plus : ∀ x y, P x → P y → P (x+y) := by
    rintro x y ⟨g,a,ha,ea⟩ ⟨h,b,hb,eb⟩
    obtain ⟨z,hz,ez⟩ := add g h
    refine ⟨g*h,a+b-z,M.sub_mem (M.add_mem ha hb) hz,?_⟩
    rw [smul_sub,smul_add,← ea,← eb,← ez]
    abel
  intro x hx
  change P x
  rw [← span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact ⟨g,0,M.zero_mem,by simp⟩
  | zero => exact zero
  | add x y _ _ hx hy => exact plus x y hx hy
  | smul r x hx ih =>
    have nat (n : ℕ) : P (n • x) := by
      induction n with
      | zero => simpa using zero
      | succ n hn => rw [succ_nsmul]; exact plus _ _ hn ih
    let n := (PadicInt.toZModPow 1 r).val
    have div : (p : ℤ_[p])^1 ∣ r - (n : ℤ_[p]) := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
        map_sub, sub_eq_zero, map_natCast]
      exact (ZMod.natCast_zmod_val _).symm
    rw [pow_one] at div
    obtain ⟨a,ha⟩ := div
    obtain ⟨g,z,hz,ez⟩ := nat n
    rw [span] at hx
    refine ⟨g,a • x + z,M.add_mem (M.smul_mem _ hx) hz,?_⟩
    rw [smul_add,← mul_smul,← ha,sub_smul,Nat.cast_smul_eq_nsmul,← ez]
    abel

theorem layer_exp_corrections {p d : ℕ} [Fact p.Prime] {T G : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T] [Group G]
    (ι : Mat d p →+* T) (cont : Continuous ι)
    (small : ∀ b : Mat d p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
      (expSeries ℚ_[p] T).radius)
    (M : Submodule ℤ_[p] (Mat d p)) (X : G → Mat d p) (one : X 1 = 0)
    (deep : ∀ x ∈ M, ∃ a, x = (p : ℤ_[p])^2 • a)
    (span : Submodule.span ℤ_[p] (Set.range X) = M)
    (step : ∀ (k : ℕ) (g h : G), X g ∈ M → X h ∈ M →
      ∃ z ∈ M, X (g * h^(p^k)) - X g - (p : ℤ_[p])^k • X h =
        (p : ℤ_[p])^(k+1) • z) :
    ∀ x ∈ M, ∀ k : ℕ, ∃ g : G, ∃ z : Mat d p,
      exp (ι (X g)) - exp (ι x) = ι ((p : ℤ_[p])^k • z) := by
  have mem (g : G) : X g ∈ M := by
    rw [← span]
    exact Submodule.subset_span ⟨g,rfl⟩
  have first := layer_first_of_span M X one span (by
    intro g h
    obtain ⟨z,hz,e⟩ := step 0 g h (mem g) (mem h)
    exact ⟨z,hz,by simpa [sub_add_eq_sub_sub] using e⟩)
  intro x hx k
  obtain ⟨g,y,hy,e⟩ := layer_corrections M X one first step x hx k
  have sm (w : Mat d p) (hw : w ∈ M) :
      ι w ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
    obtain ⟨a,rfl⟩ := deep w hw
    exact small a
  let : CompactSpace (Mat d p) := inferInstanceAs (CompactSpace (Fin d → Fin d → ℤ_[p]))
  obtain ⟨z,hz⟩ := strict_exp_difference ι cont k x (X g)
    (deep x hx) (deep _ (mem g)) ⟨y,e⟩ (sm x hx) (sm _ (mem g))
  refine ⟨g,-(y + (p : ℤ_[p]) • z),?_⟩
  rw [e,pow_succ,mul_smul] at hz
  rw [smul_neg,smul_add,map_neg,map_add,← hz]
  abel

end Q473Plus.Lie.Grid.Model
