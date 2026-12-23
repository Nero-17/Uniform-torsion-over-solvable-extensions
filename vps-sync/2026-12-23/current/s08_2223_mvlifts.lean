import ExactJoinLie19Effective
import s08_2215_aux

namespace Q473.MVLifts2223
open Q473Plus.Effect.Atlas Q473Plus.Lie.Grid Q473Plus.Lie.Greenberg

variable {σ I : Type}

theorem realize (P : MvPolynomial σ ℤ) :
    ∃ f : Formula ℤ σ, poly id f = P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨.coeff a, rfl⟩
  | add P Q ih jh =>
    obtain ⟨f, rfl⟩ := ih
    obtain ⟨g, rfl⟩ := jh
    exact ⟨.add f g, rfl⟩
  | mul_X P s ih =>
    obtain ⟨f, rfl⟩ := ih
    exact ⟨.mul f (.var s), rfl⟩

theorem syntax_eval (P : MvPolynomial σ ℤ) :
    ∃ f : Formula ℤ σ, ∀ (p : ℕ) [Fact p.Prime] (x : σ → PadicInt p),
      valueAt x f = MvPolynomial.eval₂ (Int.castRingHom (PadicInt p)) x P := by
  obtain ⟨f, rfl⟩ := realize P
  exact ⟨f, fun _ _ _ => rfl⟩

variable [Fintype σ] [DecidableEq σ] [Encodable σ] [Fintype I]

theorem mv_lifts (F : I → MvPolynomial σ ℤ) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ t : ℕ, 1 ≤ t → Q473.Approx2215.Lifts F a t := by
  classical
  choose f hf using fun i => syntax_eval (F i)
  let L := (Finset.univ : Finset I).toList.map f
  have mem (i : I) : f i ∈ L := List.mem_map.mpr ⟨i, by simp, rfl⟩
  obtain ⟨ha, solve⟩ := greenbergPrecision_spec L
  refine ⟨greenbergPrecision L, ha, ?_⟩
  intro t ht p hp x hx
  have approx : ∀ g ∈ L, (p : PadicInt p) ^ (greenbergPrecision L * t) ∣ valueAt x g := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    rw [hf i p x]
    exact hx i
  obtain ⟨y, near, zero⟩ := solve p t ht x approx
  refine ⟨y, ?_, fun s => dvd_sub_comm.mp (near s)⟩
  intro i
  rw [← hf i p y]
  exact zero _ (mem i)

-- Lie laws, representation laws and word equations share the same tuple.
theorem blocks {J K : Type} [Fintype J] [Fintype K]
    (lie : I → MvPolynomial σ ℤ) (rep : J → MvPolynomial σ ℤ)
    (word : K → MvPolynomial σ ℤ) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ t : ℕ, 1 ≤ t →
      Q473.Approx2215.Lifts (Sum.elim lie (Sum.elim rep word)) a t :=
  mv_lifts _

#print axioms realize
#print axioms syntax_eval
#print axioms mv_lifts
#print axioms blocks

end Q473.MVLifts2223
