import DGrid

noncomputable section
open scoped Classical
namespace Contracts

open Filter Topology
variable {b z c : ℝ} {f : ℕ → ℝ}

theorem near_contact (hb : 0 < b) (hz : 1 < z) (hc : critical b z = 0)
    (hf : Tendsto (fun n : ℕ => f n/(n:ℝ)) atTop (𝓝 b)) (lt : c < level b z) :
    ∀ᶠ n in atTop, c < candidate n (f n) := by
  let a := z^2-z-b
  obtain ⟨l,u,_⟩ := critical_share hb hz hc
  have v : 0 ≤ a := l.le
  have w : a < 1 := by change z^2-z-b < 1; linarith
  let g (n : ℕ) := (⌊a*n⌋₊:ℝ)
  have h := peak_limit (s:=id) (g:=g) (f:=f) hb v tendsto_id hf (floor_limit v)
    (fun n => Nat.cast_nonneg _)
  have e : profile 0 b a = level b z := limit_contact hb hz hc
  rw [e] at h
  filter_upwards [eventually_gt_atTop (0:ℕ),h.eventually_const_lt lt] with n hn h'
  have r : (0:ℝ) < n := by exact_mod_cast hn
  have k : ⌊a*n⌋₊ < n := (Nat.floor_lt (by positivity)).mpr (mul_lt_of_lt_one_left r w)
  exact h'.trans_le (((candidates (β:=f n) hn).mp le_rfl) _ k)

theorem far_contact (hb : 0 < b) (hz : 1 < z) (hc : critical b z = 0)
    (hf : Tendsto (fun n : ℕ => f n/(n:ℝ)) atTop (𝓝 b)) (lt : level b z < c) :
    ∀ᶠ n in atTop, candidate n (f n) < c := by
  by_contra h
  have bad : ∀ m : ℕ, ∃ n, m+1 ≤ n ∧ ¬ candidate n (f n) < c :=
    fun m => frequently_atTop.mp (not_eventually.mp h) (m+1)
  choose s hs large using bad
  have pos : ∀ i, 0 < s i := fun i => lt_of_lt_of_le (Nat.succ_pos _) (hs i)
  have ts : Tendsto s atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun m => (Nat.le_succ m).trans (hs m)) tendsto_id
  choose j hj eq using fun i => at_peak (pos i) (f (s i))
  let x (i : ℕ) := (j i:ℝ) / (s i:ℝ)
  have bounded : ∀ i, x i ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    have r : (0:ℝ) < s i := by exact_mod_cast pos i
    refine ⟨by unfold x; positivity,(div_le_iff₀ r).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast (hj i).le
  obtain ⟨a,ha,φ,hφ,hh⟩ := isCompact_Icc.tendsto_subseq bounded
  have vs := ts.comp hφ.tendsto_atTop
  have q := peak_limit (s:=s ∘ φ) (g:=fun i => (j (φ i):ℝ)) (f:=f ∘ s ∘ φ)
    hb ha.1 vs (hf.comp vs) hh (fun i => Nat.cast_nonneg _)
  obtain ⟨n,hn⟩ := (q.eventually_lt_const ((limit_upper hb hz hc ha.1).trans_lt lt)).exists
  exact large (φ n) ((eq (φ n)).trans_lt hn)

theorem candidate_limit (hb : 0 < b) (hz : 1 < z) (hc : critical b z = 0)
    (hf : Tendsto (fun n : ℕ => f n/(n:ℝ)) atTop (𝓝 b)) :
    Tendsto (fun n => candidate n (f n)) atTop (𝓝 (level b z)) :=
  tendsto_order.mpr ⟨fun _ => near_contact hb hz hc hf,fun _ => far_contact hb hz hc hf⟩

#print axioms near_contact
#print axioms far_contact
#print axioms candidate_limit
end Contracts

