import DCurve

noncomputable section
open scoped Classical
namespace Contracts

open Filter Topology
variable {b z : ℝ} {f : ℕ → ℝ}

theorem eventually_one (hb : 0 < b)
    (hf : Tendsto (fun n : ℕ => f n/(n:ℝ)) atTop (𝓝 b)) :
    ∀ᶠ n in atTop, 1 ≤ f n := by
  have e : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop (0:ℕ),hf.eventually_const_lt (half_lt_self hb),
    e.eventually_lt_const (half_pos hb)] with n hn l h
  exact ((div_lt_div_iff_of_pos_right (show (0:ℝ) < n by exact_mod_cast hn)).mp
    (h.trans l)).le

theorem shifted_limit (hb : 0 < b)
    (hf : Tendsto (fun n : ℕ => f n/(n:ℝ)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => (f n-((n:ℝ)-1)/f n)/n) atTop (𝓝 b) := by
  have d : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have c : Tendsto (fun n : ℕ => 1 - (1:ℝ)/n) atTop (𝓝 (1-0)) :=
    tendsto_const_nhds.sub d
  have h := hf.sub ((c.mul d).div hf hb.ne')
  rw [mul_zero,zero_div,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_one hb hf] with n hn g
  change f n/(n:ℝ)-(1-1/(n:ℝ))*(1/(n:ℝ))/(f n/n) = _
  have r : (0:ℝ) < n := by exact_mod_cast hn
  have q : 0 < f n := by linarith
  field_simp

theorem comparison_limit (hb : 0 < b) (hz : 1 < z) (hc : critical b z = 0)
    (hf : Tendsto (fun n : ℕ => f n/(n:ℝ)) atTop (𝓝 b)) :
    Tendsto (fun n => price n (f n)) atTop (𝓝 (level b z)) := by
  have hg := shifted_limit hb hf
  have bounds : ∀ᶠ n in atTop, candidate n (f n) ≤ price n (f n) ∧
      price n (f n) ≤ candidate n (f n - ((n:ℝ)-1)/f n) := by
    filter_upwards [eventually_gt_atTop (0:ℕ),eventually_one hb hf,
      eventually_one (f:=fun n => f n-((n:ℝ)-1)/f n) hb hg] with n hn h g
    exact price_sandwich hn h (lt_of_lt_of_le zero_lt_one g) le_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (candidate_limit hb hz hc hf) (candidate_limit (f:=fun n => f n-((n:ℝ)-1)/f n) hb hz hc hg)
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

/-- n here counts the other agents, so n+1 is the actual population. -/
theorem proportional_limit (hb : 0 < b) (hz : 1 < z) (hc : critical b z = 0)
    (hf : Tendsto (fun n : ℕ => f n/((n:ℝ)+1)) atTop (𝓝 b)) :
    Tendsto (fun n => price n (f n)) atTop (𝓝 (level b z)) := by
  have d : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h := hf.mul (d.add (tendsto_const_nhds (x:=(1:ℝ))))
  rw [zero_add,mul_one] at h
  apply comparison_limit hb hz hc
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have r : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  ring

theorem endpoint (hz : 1 < z) (hc : z^4-z^3-z-2 = 0) :
    Tendsto (fun n : ℕ => price n (n+1)) atTop (𝓝 (level 1 z)) := by
  have e : critical 1 z = 0 := by unfold critical; linarith
  refine proportional_limit zero_lt_one hz e ?_
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (div_self (show (n:ℝ)+1 ≠ 0 by positivity)).symm)

#print axioms eventually_one
#print axioms shifted_limit
#print axioms comparison_limit
#print axioms proportional_limit
#print axioms endpoint
end Contracts

