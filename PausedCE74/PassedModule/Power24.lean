import Power11
open MvPolynomial
namespace Cartier473
variable {σ k : Type*} [CommRing k] [DecidableEq σ]

theorem dehom24_raise (i : σ) {n d : ℕ} (F : MvPolynomial σ k)
    (hf : F.IsHomogeneous n) (hd : n ≤ d) :
    ∃ G : MvPolynomial σ k, G.IsHomogeneous d ∧ dehom11 k i G = dehom11 k i F := by
  have hx : (X i : MvPolynomial σ k).IsHomogeneous 1 := by apply isHomogeneous_X
  refine ⟨X i ^ (d - n) * F, ?_, ?_⟩
  · simpa only [Nat.mul_one, Nat.one_mul, Nat.sub_add_cancel hd] using
      (hx.pow (d - n)).mul hf
  · rw [map_mul, map_pow, dehom11_pivot, one_pow, one_mul]

theorem dehom24_lift (i : σ) (p : MvPolynomial {j : σ // j ≠ i} k) :
    ∃ n : ℕ, ∃ F : MvPolynomial σ k, F.IsHomogeneous n ∧ dehom11 k i F = p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, C a, ?_, ?_⟩
    · apply isHomogeneous_C
    · simp [dehom11]
  | add p q hp hq =>
    obtain ⟨n, F, hf, ef⟩ := hp
    obtain ⟨m, G, hg, eg⟩ := hq
    obtain ⟨A, ha, ea⟩ := dehom24_raise i F hf (le_max_left n m)
    obtain ⟨B, hb, eb⟩ := dehom24_raise i G hg (le_max_right n m)
    refine ⟨max n m, A + B, ha.add hb, ?_⟩
    rw [map_add, ea, eb, ef, eg]
  | mul_X p j hp =>
    obtain ⟨n, F, hf, ef⟩ := hp
    have hx : (X j.val : MvPolynomial σ k).IsHomogeneous 1 := by apply isHomogeneous_X
    refine ⟨n + 1, F * X j.val, hf.mul hx, ?_⟩
    rw [map_mul, ef, dehom11_other i j.val j.property]

theorem dehom24_chart (i : σ) {B : Type*} [CommRing B]
    (q : MvPolynomial {j : σ // j ≠ i} k →+* B) (hq : Function.Surjective q)
    (z : B) : ∃ a : MvPolynomial σ k, ∃ n : ℕ,
      a.IsHomogeneous n ∧ (q.comp (dehom11 k i)) a = z := by
  obtain ⟨p, rfl⟩ := hq z
  obtain ⟨n, F, hf, he⟩ := dehom24_lift i p
  exact ⟨F, n, hf, congrArg q he⟩

theorem dehom24_chart_finite (i : σ) {B ι : Type*} [CommRing B] [Fintype ι]
    (q : MvPolynomial {j : σ // j ≠ i} k →+* B) (hq : Function.Surjective q)
    (z : ι → B) : ∃ D : ℕ, ∀ d ≥ D, ∀ a : ι, ∃ F : MvPolynomial σ k,
      F.IsHomogeneous d ∧ (q.comp (dehom11 k i)) F = z a := by
  classical
  choose F n hf he using fun a => dehom24_chart i q hq (z a)
  refine ⟨Finset.univ.sup n, ?_⟩
  intro d hd a
  have h : n a ≤ d := le_trans (Finset.le_sup (f := n) (Finset.mem_univ a)) hd
  obtain ⟨G, hg, eg⟩ := dehom24_raise i (F a) (hf a) h
  exact ⟨G, hg, (congrArg q eg).trans (he a)⟩
end Cartier473
