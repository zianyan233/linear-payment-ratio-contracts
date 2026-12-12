import DGrid

noncomputable section
open scoped Classical
namespace Contracts

open Filter Topology
variable {N : ℕ} {β t : ℝ} {f : ℕ → ℝ}

theorem low_bound (hn : 0 < N) (hb : 1 ≤ β) (w : (N:ℝ)-1 ≤ β^2) :
    1 + 1/(1 + β/N) ≤ price N β ∧ price N β ≤ 2 := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have b : 0 < β := by linarith
  have r : (N:ℝ) < radius N β 0 := by linarith [(radius_spec n b le_rfl).1]
  have h := ((candidates (β:=β) hn).mp le_rfl) 0 hn
  rw [Nat.cast_zero,← (meets n b le_rfl n).1] at h
  simp only [frame,zero_mul,sub_zero,zero_div,div_one] at h
  refine ⟨le_trans ?_ (h.trans (price_lower hn hb w)),price_cap (two hn hb w)⟩
  apply add_le_add_right
  have q : 0 < radius N β 0 := n.trans r
  apply one_div_le_one_div_of_le (by unfold knot; positivity)
  rw [knot,← mul_div_assoc,mul_one]
  exact add_le_add_right (div_le_div_of_nonneg_left b.le n r.le) _

theorem sublinear (hf : Tendsto (fun n : ℕ => f n/(n:ℝ)) atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, 1 ≤ f n) (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)-1 ≤ (f n)^2) :
    Tendsto (fun n => price n (f n)) atTop (𝓝 2) := by
  have h : Tendsto (fun n : ℕ => 1 + 1/(1 + f n/(n:ℝ))) atTop (𝓝 2) := by
    have p := (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(1:ℝ))).div
      ((tendsto_const_nhds (x:=(1:ℝ))).add hf) (by norm_num))
    norm_num at p
    simpa only [one_div] using p
  have a : ∀ᶠ n in atTop, 1 + 1/(1 + f n/(n:ℝ)) ≤ price n (f n) ∧
      price n (f n) ≤ 2 := by
    filter_upwards [eventually_gt_atTop (0:ℕ),hb,hw] with n hn e w using low_bound hn e w
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (a.mono fun _ j => j.1) (a.mono fun _ j => j.2)

theorem high_bound (hn : 0 < N) (hb : 1 ≤ β) (ht : 0 < t) (hh : t ≤ 1/2)
    (tiny : (N:ℝ)/β ≤ t^2) : 1 ≤ price N β ∧ price N β ≤ 1+2*t := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have b : 0 < β := by linarith
  have nt := (div_le_iff₀ b).mp tiny
  have nb : (N:ℝ) ≤ β :=
    nt.trans (mul_le_of_le_one_left b.le (by nlinarith))
  have w : (N:ℝ)*((N:ℝ)-1) ≤ β^2 := by
    have a : (1:ℝ) ≤ N := by exact_mod_cast hn
    rw [sq]
    exact mul_le_mul nb (by linarith) (by linarith) b.le
  have wu : (N:ℝ)-1 ≤ β^2 := by nlinarith
  refine ⟨le_csSup ⟨_,controls (two hn hb wu)⟩ (ratio_one N β),price_cap ?_⟩
  apply upper hn hb b (by linarith) wu
  intro u hu
  by_cases h : (N:ℝ)*u ≤ t
  · have f : 0 < 1-(N:ℝ)*u := by linarith
    refine ⟨N,le_rfl,⟨f,?_⟩,.inl ⟨rfl,w⟩⟩
    rw [frame,div_self n.ne',sub_self,zero_div,add_zero,div_le_iff₀ f]
    nlinarith [mul_le_mul_of_nonneg_left h ht.le]
  · have key : 1 ≤ t*β*u := by
      apply le_of_mul_le_mul_left _ ht
      nlinarith [mul_le_mul_of_nonneg_right nt hu]
    refine ⟨0,Nat.zero_le _,⟨by simp,?_⟩,.inl ⟨rfl,by simp [sq_nonneg]⟩⟩
    simp only [frame,Nat.cast_zero,zero_mul,sub_zero,zero_div,div_one]
    apply add_le_add_right
    rw [div_le_iff₀ (by positivity)]
    linarith

theorem superlinear (hf : Tendsto (fun n : ℕ => (n:ℝ)/f n) atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, 1 ≤ f n) :
    Tendsto (fun n => price n (f n)) atTop (𝓝 1) := by
  have h : ∀ t : ℝ, 0 < t → t ≤ 1/2 →
      ∀ᶠ n in atTop, 1 ≤ price n (f n) ∧ price n (f n) ≤ 1+2*t := by
    intro t hp hl
    filter_upwards [eventually_gt_atTop (0:ℕ),hb,hf.eventually_lt_const (sq_pos_of_pos hp)]
      with n hn e w using high_bound hn e hp hl w.le
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro c hc
    exact (h (1/2) (by norm_num) le_rfl).mono fun _ hh => hc.trans_le hh.1
  · intro c hc
    let t := min (1/2) ((c-1)/4)
    have p : 0 < t := lt_min (by norm_num) (by linarith)
    have l : t ≤ (c-1)/4 := min_le_right _ _
    exact (h t p (min_le_left _ _)).mono fun _ hh => hh.2.trans_lt (by linarith)

#print axioms low_bound
#print axioms sublinear
#print axioms high_bound
#print axioms superlinear
end Contracts

