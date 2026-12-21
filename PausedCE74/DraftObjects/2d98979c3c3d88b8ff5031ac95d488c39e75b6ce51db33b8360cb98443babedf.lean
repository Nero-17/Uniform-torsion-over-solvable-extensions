import Q473VolumeFactorialLoss
import Q473VolumeWindingComponents
open Filter Topology
namespace Q473Plus.Cad

theorem winding_factorial_loss {J Λ : Type} [Fintype J] [AddCommGroup Λ]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (H : ∀ n i, C n i → AddSubgroup Λ) [∀ n i c, Finite (Λ ⧸ H n i c)]
    (v : J → Λ) (sheet : ∀ n i, (Σ c, Λ ⧸ H n i c) ≃ D n)
    (e deg : ∀ n i, C n i → ℕ)
    (least : ∀ n i c, IsLeast {a : ℕ | 0 < a ∧ a • v i ∈ H n i c} (e n i c))
    (size : ∀ n i c, Nat.card (Λ ⧸ H n i c) = e n i c * deg n i c)
    (mark : ∀ n i, Finset (C n i))
    (r : ℕ) (boundary : J → Polynomial ℝ) (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (boundary i).coeff r = intersection i)
    (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ))
    (mass : ∀ i, Tendsto (fun n =>
      ((∑ c ∈ mark n i, e n i c * deg n i c : ℕ) : ℝ) /
        ((∑ c, e n i c * deg n i c : ℕ) : ℝ)) atTop (𝓝 0))
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) :
    let rank := fun n i => ∑ c ∈ mark n i, e n i c * deg n i c
    let p := fun n i => Polynomial.C (rank n i : ℝ) * boundary i + error n i
    (∀ n, 0 < Fintype.card (D n)) ∧
    (∀ n i, (∑ c, e n i c * deg n i c) = Fintype.card (D n)) ∧
    (∀ n, (∑ i, ((r+1).factorial : ℝ) * (p n i).coeff r) =
      (r + 1 : ℝ) * ∑ i, intersection i * rank n i) ∧
    Tendsto (fun k => (∑ i, ((r+1).factorial : ℝ) * (p (s k) i).coeff r) /
      Fintype.card (D (s k))) atTop (𝓝 0) := by
  classical
  intro rank p
  have total (n : ℕ) (i : J) :
      (∑ c, e n i c * deg n i c) = Fintype.card (D n) := by
    obtain ⟨a,d,ha,hd,E,_,_⟩ := Q473.Volume.winding_component_sheets (H n i) (v i)
    have h1 : a = e n i := funext fun c => (ha c).unique (least n i c)
    subst a
    have h2 : d = deg n i := funext fun c =>
      Nat.eq_of_mul_eq_mul_left (least n i c).1.1 ((hd c).symm.trans (size n i c))
    subst d
    simpa only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_congr (E.trans (sheet n i))
  have hm : ∀ i, Tendsto (fun n => (rank n i : ℝ) / Fintype.card (D n)) atTop (𝓝 0) := by
    intro i
    simpa only [rank, total] using mass i
  obtain ⟨eq,lim⟩ := volume_boundary_factorial_loss r boundary intersection lead rank
    error small (fun n => Fintype.card (D n)) hm
  exact ⟨fun _ => Fintype.card_pos, total, eq, lim.comp hs⟩

end Q473Plus.Cad
