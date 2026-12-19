import Q473Plus.Lie.RadiusExtension
import Q473Plus.Lie.LowDisk
namespace Q473Plus.Lie
open Q473Plus.Exact NormedSpace Filter Topology Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]
    [Module.IsTorsionFree ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    [CompleteSpace A] [IsUltrametricDist A]
theorem fixed_disk (hr : 0 < (expSeries ℚ_[p] A).radius)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (br : ∀ x y, B x y = x*y-y*x)
    (P : Submodule ℤ_[p] A) (fg : P.FG)
    (power : ∀ x ∈ P, ∀ y ∈ P, B x y ∈ scaled (p : ℤ_[p]) 12 P)
    (bound : ∀ x ∈ P, ‖x‖ ≤ ((p : ℝ)⁻¹)^2)
    (small : ∀ x ∈ P, x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (ref : FreeLieReferences p) :
    ∃ I J : Type, ∀ x ∈ P, ∀ y ∈ P,
      (∃ (z t : A) (f : I → A), z ∈ P ∧ exp z = exp x * exp y ∧
        (2 : ℤ_[p]) • t = B x y ∧ HasSum f (z - (x+y) - t) ∧
        ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i)) ∧
      (∃ (z : A) (f : J → A), z ∈ P ∧ exp z = exp x * exp y * exp (-x) * exp (-y) ∧
        HasSum f (z - B x y) ∧
        ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i)) := by
  have jac (x y z : A) : B x (B y z) = B (B x y) z + B y (B x z) := by
    simp only [br]
    noncomm_ring
  obtain ⟨F,G,h⟩ := matrixRemainder hr
  obtain ⟨hF,hG⟩ := free_dynkin hr B br ref F G h
  obtain ⟨U,hU,right⟩ := localProducts hr
  have ev := (continuous_fst.tendsto (0 : A × A)).eventually (show ∀ᶠ a in 𝓝 (0 : A), a ∈ U from hU)
  have ev' := (continuous_snd.tendsto (0 : A × A)).eventually (show ∀ᶠ a in 𝓝 (0 : A), a ∈ U from hU)
  obtain ⟨I,prod⟩ := radius_extension hr B jac P fg power bound F hF
    (fun z => exp z.1 * exp z.2) (fun z => z.1+z.2+(2 : ℚ_[p])⁻¹ • (z.1*z.2-z.2*z.1))
    (h.mono fun _ hi => hi.1) ((ev.and ev').mono fun _ hz => (right _ hz.1 _ hz.2).1)
  obtain ⟨J,comm⟩ := radius_extension hr B jac P fg power bound G hG
    (fun z => exp z.1 * exp z.2 * exp (-z.1) * exp (-z.2)) (fun z => z.1*z.2-z.2*z.1)
    (h.mono fun _ hi => hi.2) ((ev.and ev').mono fun _ hz => (right _ hz.1 _ hz.2).2)
  have disk (x : A) (hx : x ∈ P) : absoluteDisk (fun t : ℚ_[p] => exp (t • x)) := by
    apply absolute_exp
    intro t ht
    let a : ℤ_[p] := ⟨t,ht⟩
    have ha := small _ (P.smul_mem a hx)
    rwa [← IsScalarTower.algebraMap_smul ℚ_[p] a] at ha
  refine ⟨I,J,?_⟩
  intro x hx y hy
  obtain ⟨l,m,hl,hm,hs⟩ := low_disk P hx hy (by rw [← br]; exact power x hx y hy)
  have dp := (disk x hx).mul (disk y hy)
  have dc := (dp.mul (disk _ (P.neg_mem hx))).mul (disk _ (P.neg_mem hy))
  obtain ⟨w,f,hw,he,hf,words⟩ := prod x hx y hy dp.disk l hl (fun t => (hs t).1)
  obtain ⟨v,g,hv,hg,sg,wg⟩ := comm x hx y hy (by simpa only [Prod.smul_fst,Prod.smul_snd,smul_neg] using dc.disk) m hm (fun t => (hs t).2)
  let t := (2 : ℚ_[p])⁻¹ • (x*y-y*x)
  have a : x+y+t ∈ P := by
    have ha : HasSum l (x+y+t) := by simpa [t] using (hs 1).1
    exact (Submodule.isCompact_of_fg fg).isClosed.mem_of_tendsto ha
      (Eventually.of_forall fun s => P.sum_mem (fun i _ => hl i))
  have b : x*y-y*x ∈ P := by
    have hb : HasSum m (x*y-y*x) := by simpa using (hs 1).2
    exact (Submodule.isCompact_of_fg fg).isClosed.mem_of_tendsto hb
      (Eventually.of_forall fun s => P.sum_mem (fun i _ => hm i))
  refine ⟨⟨_,t,f,P.add_mem hw a,he,?_,?_,words⟩,⟨_,g,P.add_mem hv b,hg,?_,wg⟩⟩
  · rw [br,← IsScalarTower.algebraMap_smul ℚ_[p] (2 : ℤ_[p]) t,map_ofNat]
    exact smul_inv_smul₀ (by norm_num : (2 : ℚ_[p]) ≠ 0) _
  · convert hf using 1
    abel
  · rwa [br,add_sub_cancel_right]
end Q473Plus.Lie
