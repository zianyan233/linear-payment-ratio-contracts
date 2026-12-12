import DShape

noncomputable section
open scoped Classical
namespace Contracts

def slack (N β K j u : ℝ) :=
  K * (1 - j*u)*(1 + β*u) - (1 + β*u) - (1 - j/N)*(1 - j*u)

def Fits (N β K j u : ℝ) :=
  0 < 1 - j*u ∧ frame N β j u ≤ K

variable {N β K j u a b : ℝ}

theorem fits_iff (ha : 0 < 1 - j*u) (hd : 0 < 1 + β*u) :
    Fits N β K j u ↔ 0 ≤ slack N β K j u := by
  unfold Fits frame slack
  rw [and_iff_right ha,div_add_div _ _ ha.ne' hd.ne']
  rw [div_le_iff₀ (mul_pos ha hd)]
  constructor <;> intro h <;> linarith

theorem chord (hb : 0 < β) (hk : 0 ≤ K) (hj : 0 ≤ j) (ha : 0 ≤ a)
    (hu : a ≤ u) (hv : u ≤ b)
    (p : Fits N β K j a) (q : Fits N β K j b) : Fits N β K j u := by
  rcases (hu.trans hv).eq_or_lt with e|e
  · rwa [show u = a by linarith]
  have a' : 0 ≤ u := ha.trans hu
  have b' : 0 ≤ b := a'.trans hv
  have hp := (fits_iff p.1 (by positivity : 0 < 1+β*a)).mp p
  have hq := (fits_iff q.1 (by positivity : 0 < 1+β*b)).mp q
  have h : 0 < 1 - j*u := by linarith [q.1,mul_le_mul_of_nonneg_left hv hj]
  rw [fits_iff h (by positivity : 0 < 1+β*u)]
  have pos : 0 < b-a := by linarith
  apply nonneg_of_mul_nonneg_left _ pos
  rw [show slack N β K j u * (b-a) =
      slack N β K j a * (b-u) + slack N β K j b * (u-a)
        + K*j*β*(b-a)*(u-a)*(b-u) by unfold slack; ring]
  have pa : 0 ≤ u-a := by linarith
  have pb : 0 ≤ b-u := by linarith
  positivity

theorem leftmost (hb : 0 < β) (ha : 0 ≤ a) (h : a ≤ u)
    (p : Fits N β K 0 a) : Fits N β K 0 u := by
  refine ⟨by simp,le_trans ?_ p.2⟩
  simp only [frame,zero_mul,sub_zero,zero_div,div_one]
  exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
    (by linarith [mul_le_mul_of_nonneg_left h hb.le]))


/-- Only the junction values need to be checked. -/
theorem covering (hn : 0 < N) (hb : 0 < β) (hk : 0 ≤ K)
    (peaks : ∀ i : ℕ, (i:ℝ) < N → peak N β i ≤ K)
    {J : ℕ} (hj : (J:ℝ) ≤ N)
    (ha : 0 ≤ a) (fa : Fits N β K J a) (hu : a ≤ u) :
    ∃ i : ℕ, i ≤ J ∧ Fits N β K i u := by
  induction J generalizing a with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    rw [Nat.cast_zero] at fa ⊢
    exact leftmost hb ha hu fa
  | succ i ih =>
    rw [Nat.cast_succ] at hj fa
    have hi : (i:ℝ) < N := by linarith
    obtain ⟨_,ku,p,q⟩ := knot_spec hn hb (Nat.cast_nonneg i) hi
    obtain ⟨b,c⟩ := meets hn hb (Nat.cast_nonneg i) hi
    rcases le_total u (knot N β i) with lo|up
    · refine ⟨i+1,le_rfl,?_⟩
      rw [Nat.cast_succ]
      exact chord hb hk (by positivity) ha hu lo fa ⟨p,c.le.trans (peaks i hi)⟩
    · obtain ⟨j,jl,jf⟩ := ih hi.le ku.le ⟨q,b.le.trans (peaks i hi)⟩ up
      exact ⟨j,Nat.le_succ_of_le jl,jf⟩

theorem cover_from_zero (hn : 0 < N) (hb : 0 < β) (hk : 0 ≤ K)
    (peaks : ∀ i : ℕ, (i:ℝ) < N → peak N β i ≤ K)
    {J : ℕ} (hj : (J:ℝ) ≤ N) (hj' : 2 - J/N ≤ K) (hu : 0 ≤ u) :
    ∃ i : ℕ, i ≤ J ∧ Fits N β K i u := by
  apply covering hn hb hk peaks hj le_rfl _ hu
  refine ⟨by simp,?_⟩
  simp only [frame,mul_zero,sub_zero,add_zero,div_one]
  linarith

theorem first_peak (hn : 0 < N) (hb : 0 < β) :
    peak N β 0 = 1 + 1/(1+β*knot N β 0) := by
  rw [← (meets hn hb le_rfl hn).1]
  simp [frame]

theorem price_floor (hn : 0 < N) (hb : 0 < β) :
    1 ≤ peak N β 0 := by
  have k := (knot_spec hn hb le_rfl hn).2.1
  rw [first_peak hn hb]
  exact le_add_of_nonneg_right (by positivity)

theorem short_floor (hn : 0 < N) (hb : 0 < β) (small : β ≤ N) :
    3/2 ≤ peak N β 0 := by
  have k := (knot_spec hn hb le_rfl hn).2.1
  have hr := (radius_spec hn hb (j:=0) le_rfl).1
  have h : β * knot N β 0 ≤ 1 := by
    rw [knot,← div_eq_mul_one_div]
    exact (div_le_one (by linarith)).mpr (by linarith)
  rw [first_peak hn hb]
  have e := one_div_le_one_div_of_le (by positivity : 0 < 1+β*knot N β 0)
    (by linarith : 1+β*knot N β 0 ≤ 2)
  linarith

#print axioms covering
#print axioms cover_from_zero
#print axioms price_floor
#print axioms short_floor
#print axioms fits_iff
#print axioms chord
#print axioms leftmost
end Contracts

