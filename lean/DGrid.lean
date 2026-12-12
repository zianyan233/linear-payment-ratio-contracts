import DPrice
import DProfile
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open scoped Classical
namespace Contracts

open Filter Topology

theorem scaling {N b j : ℝ} (hn : 0 < N) (hb : 0 < b) (hj : 0 ≤ j) :
    peak N b j = profile (1/N) (b/N) (j/N) := by
  have gr : atGrid (1/N) (b/N) (j/N) = (radius N b j-j)/N := by
    unfold atGrid radius
    rw [show (1+1/N)^2+4*(j/N+b/N) = ((N+1)^2+4*N*(j+b))/N^2 by field_simp,
      Real.sqrt_div (by positivity),Real.sqrt_sq hn.le]
    field_simp; ring
  have r : 0 < radius N b j := by linarith [(radius_spec hn hb hj).1]
  unfold peak head knot profile
  rw [gr]
  congr 1
  · ring
  · rw [show j/N+(radius N b j-j)/N = radius N b j/N by ring]
    field_simp

variable {b a : ℝ} {d f g : ℕ → ℝ}

theorem grid_limit (hd : Tendsto d atTop (𝓝 0)) (hf : Tendsto f atTop (𝓝 b))
    (hg : Tendsto g atTop (𝓝 a)) :
    Tendsto (fun n => atGrid (d n) (f n) (g n)) atTop (𝓝 (atGrid 0 b a)) := by
  have h : Tendsto (fun n => (1+d n)^2+4*(g n+f n)) atTop (𝓝 ((1+0)^2+4*(a+b))) :=
    ((tendsto_const_nhds.add hd).pow 2).add (tendsto_const_nhds.mul (hg.add hf))
  exact ((tendsto_const_nhds.add hd).add h.sqrt).div_const 2

theorem profile_limit (hb : 0 < b) (ha : 0 ≤ a)
    (hd : Tendsto d atTop (𝓝 0)) (hf : Tendsto f atTop (𝓝 b))
    (hg : Tendsto g atTop (𝓝 a)) :
    Tendsto (fun n => profile (d n) (f n) (g n)) atTop (𝓝 (profile 0 b a)) := by
  have h := grid_limit hd hf hg
  have q : 0 < a+atGrid 0 b a := by linarith [(on_curve hb ha).1]
  have v : 0 < 1+b/(a+atGrid 0 b a) := by positivity
  exact (((h.sub hg).sub hd).add tendsto_const_nhds).div
    (tendsto_const_nhds.add (hf.div (hg.add h) q.ne')) v.ne'

theorem peak_limit (hb : 0 < b) (ha : 0 ≤ a)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hf : Tendsto (fun n => f n/(s n:ℝ)) atTop (𝓝 b))
    (hg : Tendsto (fun n => g n/(s n:ℝ)) atTop (𝓝 a)) (non : ∀ n, 0 ≤ g n) :
    Tendsto (fun n => peak (s n) (f n) (g n)) atTop (𝓝 (profile 0 b a)) := by
  have h : Tendsto (fun n => (1:ℝ)/(s n:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hs
  refine (profile_limit hb ha h hf hg).congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0),hf.eventually_const_lt hb] with n hn hp
  have hn' : (0:ℝ) < s n := by exact_mod_cast hn
  have t := (lt_div_iff₀ hn').mp hp
  exact (scaling hn' (by simpa using t) (non n)).symm

theorem floor_limit (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (⌊a*n⌋₊:ℝ)/(n:ℝ)) atTop (𝓝 a) := by
  have h : Tendsto (fun n : ℕ => a-(1:ℝ)/(n:ℝ)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have r : (0:ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ r,sub_mul,div_mul_cancel₀ _ r.ne']
    linarith [Nat.lt_floor_add_one (a*n)]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (div_le_iff₀ (show (0:ℝ)<n by exact_mod_cast hn)).mpr (Nat.floor_le (by positivity))

#print axioms scaling
#print axioms grid_limit
#print axioms profile_limit
#print axioms peak_limit
#print axioms floor_limit
end Contracts

