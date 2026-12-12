import DChord

noncomputable section
open scoped Classical
namespace Contracts

def Crossings (N : ℕ) (β K : ℝ) := ∀ i : ℕ, i < N → peak N β i ≤ K

/-- N is the number of agents other than the distinguished agent. -/
def Near (N : ℕ) (β : ℝ) := (((N+1)/2 : ℕ):ℝ) * ((N:ℝ)-1) ≤ β^2

def Menu (N : ℕ) (β γ K : ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u → ∃ j : ℕ, j ≤ N ∧ Fits N γ K j u ∧
    ((γ = β ∧ (j:ℝ)*((N:ℝ)-1) ≤ β^2) ∨ γ ≤ β - ((N:ℝ)-1)/β)

variable {N : ℕ} {β γ K : ℝ}

theorem cross_floor (hn : 0 < N) (hb : 0 < β) (c : Crossings N β K) : 1 ≤ K := by
  have a := c 0 hn
  rw [Nat.cast_zero] at a
  exact (price_floor (by exact_mod_cast hn) hb).trans a

theorem near_width (hn : 0 < N) (b : Near N β) : (N:ℝ)-1 ≤ β^2 := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hn
  have a : (1:ℝ) ≤ (((N+1)/2 : ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ (N+1)/2)
  exact (le_mul_of_one_le_left (sub_nonneg.mpr h) a).trans b

theorem near_menu (hn : 0 < N) (hb : 0 < β) (b : Near N β)
    (p : Crossings N β K) : Menu N β β K := by
  intro u hu
  have h : (1:ℝ) ≤ N := by exact_mod_cast hn
  have n : (0:ℝ) < N := by positivity
  have hk := cross_floor hn hb p
  have c := fun (i : ℕ) (iN : (i:ℝ) < N) => p i (by exact_mod_cast iN)
  by_cases large : (N:ℝ) ≤ β
  · obtain ⟨i,hi,fit⟩ := cover_from_zero n hb (by linarith : 0 ≤ K)
      c (J:=N) le_rfl (by rw [div_self n.ne']; linarith) hu
    refine ⟨i,hi,fit,.inl ⟨rfl,?_⟩⟩
    have y : (i:ℝ) ≤ N := by exact_mod_cast hi
    rw [sq]
    exact mul_le_mul (y.trans large) (by linarith) (by linarith) hb.le
  · have pk := p 0 hn
    rw [Nat.cast_zero] at pk
    have k' := (short_floor n hb (le_of_not_ge large)).trans pk
    let J := (N+1)/2
    have jn : J ≤ N := by unfold J; omega
    have jr : (J:ℝ) ≤ N := by exact_mod_cast jn
    have half : (1:ℝ)/2 ≤ (J:ℝ)/N := by
      rw [div_le_div_iff₀ (by norm_num) n]
      have e : (N:ℝ) ≤ (J:ℝ)*2 := by exact_mod_cast (by unfold J; omega : N ≤ J*2)
      linarith
    obtain ⟨i,hi,fit⟩ := cover_from_zero n hb (by linarith : 0 ≤ K) c jr (by linarith) hu
    refine ⟨i,hi.trans jn,fit,.inl ⟨rfl,?_⟩⟩
    have y : (i:ℝ) ≤ J := by exact_mod_cast hi
    exact (mul_le_mul_of_nonneg_right y (by linarith)).trans b

theorem reduced_menu (hn : 0 < N) (hg : 0 < γ) (r : γ ≤ β - ((N:ℝ)-1)/β)
    (p : Crossings N γ K) : Menu N β γ K := by
  intro u hu
  have n : (0:ℝ) < N := by positivity
  have hk := cross_floor hn hg p
  obtain ⟨i,hi,fit⟩ := cover_from_zero n hg (by linarith : 0 ≤ K)
    (fun i h => p i (by exact_mod_cast h)) (J:=N) le_rfl (by rw [div_self n.ne']; linarith) hu
  exact ⟨i,hi,fit,.inr r⟩

theorem blend {u V R L : ℝ} (hn : 0 < N) (hg : 0 < γ) (hu : 0 ≤ u) (hv : 0 ≤ V)
    {i : ℕ} (hi : i ≤ N) (fit : Fits N γ K i u)
    (cheap : (1+γ*u)*L ≤ V)
    (mixed : (1-i*u)*(R-(1-i/(N:ℝ))*L) ≤ V) : R ≤ K*V := by
  have n : (0:ℝ) < N := by positivity
  have t : (i:ℝ) ≤ N := by exact_mod_cast hi
  have w : 0 ≤ 1-i/(N:ℝ) := sub_nonneg.mpr ((div_le_one n).mpr t)
  have dm := (le_div_iff₀ fit.1).mpr (by rwa [mul_comm] : (R-(1-i/(N:ℝ))*L)*(1-i*u) ≤ V)
  have dc := (le_div_iff₀ (by positivity : 0 < 1+γ*u)).mpr
    (by rwa [mul_comm] : L*(1+γ*u) ≤ V)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right fit.2 hv)
  rw [frame,add_mul,div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div,mul_div_assoc]
  linarith only [dm,mul_le_mul_of_nonneg_left dc w]

#print axioms near_width
#print axioms near_menu
#print axioms reduced_menu
#print axioms blend
end Contracts

