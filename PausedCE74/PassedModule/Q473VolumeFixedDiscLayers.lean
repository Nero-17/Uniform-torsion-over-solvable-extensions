import Mathlib
namespace Q473Plus.Cad
def rootDiscExpand {K : Type*} [Zero K] (d : ℕ) (g : ℕ → K) (n : ℕ) : K :=
  if d ∣ n then g (n / d) else 0

theorem rootDiscFixed {K : Type*} [Field K] (d : ℕ) (hd : 0 < d)
    (χ : ℕ → K) (hχ : ∀ n, χ n = 1 ↔ d ∣ n) (f : ℕ → K) :
    (∀ n, χ n * f n = f n) ↔ ∃! g : ℕ → K, rootDiscExpand d g = f := by
  constructor
  · intro hf
    refine ⟨fun t => f (t*d), ?_, ?_⟩
    · funext n
      by_cases hn : d ∣ n
      · simp only [rootDiscExpand, if_pos hn, Nat.div_mul_cancel hn]
      · have hz : f n = 0 := by
          by_contra hne
          have h : χ n = 1 := mul_right_cancel₀ hne ((hf n).trans (one_mul (f n)).symm)
          exact hn ((hχ n).mp h)
        simp only [rootDiscExpand, if_neg hn, hz]
    · intro g hg
      funext t
      have he := congrFun hg (t*d)
      simpa [rootDiscExpand, Nat.mul_div_cancel _ hd] using he
  · rintro ⟨g,rfl,_⟩ n
    by_cases hn : d ∣ n
    · rw [(hχ n).mpr hn, one_mul]
    · simp [rootDiscExpand, hn]

theorem volume_twist_cancel_before_reduction
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    (π : R →+* S) {a b e u v : R} (he : e ≠ 0) (m j : ℕ)
    (h : a * e ^ j = b * (v * e) ^ j * u ^ m) :
    π a = π b * π u ^ m * π v ^ j := by
  have eq : a = b * u ^ m * v ^ j := by
    apply mul_right_cancel₀ (pow_ne_zero j he)
    rw [h, mul_pow]
    ring
  rw [eq, map_mul, map_mul, map_pow, map_pow]

open Module
theorem volume_twist_cumulative {A : Type} [AddCommGroup A] [Module ℂ A]
    [FiniteDimensional ℂ A] (V : ℕ → Submodule ℂ A)
    (F : ℕ → Type) [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)]
    (restrict : ∀ j, V j →ₗ[ℂ] F j)
    (order : ∀ j (s : V j), restrict j s = 0 ↔ s.val ∈ V (j+1))
    (m b : ℕ) (bound : ∀ j < m, finrank ℂ (LinearMap.range (restrict j)) ≤ b) :
    finrank ℂ (V 0) ≤ finrank ℂ (V m) + m * b := by
  induction m with
  | zero => simp
  | succ m ih =>
    let embed : LinearMap.ker (restrict m) →ₗ[ℂ] V (m+1) :=
      ((V m).subtype.comp (LinearMap.ker (restrict m)).subtype).codRestrict
        (V (m+1)) (fun s => (order m s.val).mp s.property)
    have hinj : Function.Injective embed := by
      intro s t h
      have hv : (embed s).val = (embed t).val := congrArg (fun z : V (m+1) => z.val) h
      exact Subtype.ext (Subtype.ext hv)
    have hdim := LinearMap.finrank_le_finrank_of_injective hinj
    have he := (restrict m).finrank_range_add_finrank_ker
    have hi := ih (fun j hj => bound j (Nat.lt_succ_of_lt hj))
    have hb := bound m (Nat.lt_succ_self m)
    rw [Nat.succ_mul]
    omega
end Q473Plus.Cad

