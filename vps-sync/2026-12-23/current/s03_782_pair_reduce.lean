import s03_782_factor

namespace Q473.CE74.PairReduce782
open Move782 Factor782
open Q473.Blocks782 (symp)

variable {K : Type*} [Field K]

def e₃ : V K := (0,0,1,0)

private theorem pairing (g : symp K) :
    B (g.val e₁) (g.val e₃) = 1 := by
  have h : B (g.val e₁) (g.val e₃) = B (e₁ : V K) e₃ :=
    g.property e₁ e₃
  rw [h]
  simp [B, e₁, e₃]

private theorem cancel (a g : symp K) (x : V K) (h : a.val x = g.val x) :
    (a⁻¹ * g).val x = x := by
  change a.val.symm (g.val x) = x
  rw [← h, Equiv.symm_apply_apply]

private theorem second (y : V K) (hy : B e₁ y = 1) :
    ∃ d : symp K, d ∈ generated K ∧ d.val e₁ = e₁ ∧ d.val e₃ = y := by
  have hr : y.2.2.1 = 1 := by simpa [B, e₁] using hy
  let z : V K := (y.1 - 1,0,1,0)
  have hz : B y z = 1 := by simp [B, z, hr] <;> ring
  have ha : transvection e₁ (y.1 - 1) e₃ = z := by
    change T e₁ (y.1 - 1) e₃ = z
    ext <;> simp [T, B, e₁, e₃, z]
  have hb : transvection e₁ (y.1 - 1) e₁ = e₁ := by
    change T e₁ (y.1 - 1) e₁ = e₁
    simp [T, Move782.self]
  have hc : transvection (y-z) (B y z)⁻¹ e₁ = e₁ := by
    change T (y-z) (B y z)⁻¹ e₁ = e₁
    have hzero : B (y-z) e₁ = 0 := by simp [B, e₁, z, hr]
    simp [T, hzero]
  refine ⟨tr (y-z) (B y z)⁻¹ * tr e₁ (y.1 - 1),
    (generated K).mul_mem (tr_mem _ _) (tr_mem _ _), ?_, ?_⟩
  · change transvection (y-z) (B y z)⁻¹ (transvection e₁ (y.1 - 1) e₁) = e₁
    rw [hb, hc]
  · change transvection (y-z) (B y z)⁻¹ (transvection e₁ (y.1 - 1) e₃) = y
    rw [ha]
    exact Move782.step z y (by rw [hz]; exact one_ne_zero)

theorem pair_reduce (g : symp K) :
    ∃ h : symp K, h ∈ generated K ∧
      (h * g).val (1,0,0,0) = (1,0,0,0) ∧
      (h * g).val (0,0,1,0) = (0,0,1,0) := by
  have hn : g.val e₁ ≠ 0 := by
    intro he
    have hp := pairing g
    rw [he] at hp
    simp [B] at hp
  obtain ⟨u,w,a,b,hm⟩ := Move782.move (g.val e₁) hn
  let c := tr w b * tr u a
  have hcm : c ∈ generated K := (generated K).mul_mem (tr_mem _ _) (tr_mem _ _)
  let r := c⁻¹ * g
  have hr : r.val e₁ = e₁ := cancel c g e₁ hm
  have hp := pairing r
  rw [hr] at hp
  obtain ⟨d,hd,h₁,h₃⟩ := second (r.val e₃) hp
  refine ⟨d⁻¹ * c⁻¹, (generated K).mul_mem ((generated K).inv_mem hd)
    ((generated K).inv_mem hcm), ?_⟩
  rw [mul_assoc]
  exact ⟨cancel d r e₁ (h₁.trans hr.symm), cancel d r e₃ h₃⟩

end Q473.CE74.PairReduce782
