import DMenu

noncomputable section
open scoped Classical
namespace Contracts

/-- C is the possible extra charge in the stand-alone cheap offer.
    X is the sum of the original cheap payments, m their maximum. -/
def levy (N : ℕ) (β m : ℝ) := ((N:ℝ)-1)*(m/β)

variable {N j : ℕ} {M m X D β γ : ℝ}

theorem covered_levy (hn : 0 < N) (hb : 0 < β) (width : (N:ℝ)-1 ≤ β^2)
    (mp : 0 ≤ M) (mc : m ≤ M/β) : levy N β m ≤ M := by
  have n : (1:ℝ) ≤ N := by exact_mod_cast hn
  have a := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right mc hb.le)
    (sub_nonneg.mpr n)
  unfold levy
  refine a.trans ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right width mp]

theorem charge (hn : 0 < N) (hb : 0 < β) (hg : 0 < γ)
    (m0 : 0 ≤ m) (mc : m ≤ M/β) (mX : m ≤ X)
    (gate : (γ = β ∧ (j:ℝ)*((N:ℝ)-1) ≤ β^2) ∨ γ ≤ β - ((N:ℝ)-1)/β)
    (hd : 0 < D) :
    (1-j*((M-levy N β m)/(γ*D)))*D ≤ D + X - j*(M/β) := by
  have n : (1:ℝ) ≤ N := by exact_mod_cast hn
  have k : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have a : (1-j*((M-levy N β m)/(γ*D)))*D =
      D - j*((M-levy N β m)/γ) := by field_simp
  rw [a]
  rcases gate with ⟨rfl,chk⟩|chk
  · have v : (j:ℝ)*(levy N γ m/γ) ≤ m := by
      unfold levy
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right chk m0]
    rw [sub_div]
    linarith only [v,mX]
  · have v : M/β ≤ (M-levy N β m)/γ := by
      rw [le_div_iff₀ hg]
      have pa := m0.trans mc
      have a1 := mul_le_mul_of_nonneg_left chk pa
      have a2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right mc hb.le)
        (sub_nonneg.mpr n)
      unfold levy
      have e : (M/β)*(β-((N:ℝ)-1)/β) + ((N:ℝ)-1)*(M/β/β) = M := by
        field_simp
        ring
      linarith only [a1,a2,e]
    linarith only [m0,mX,mul_le_mul_of_nonneg_left v k]

#print axioms covered_levy
#print axioms charge
end Contracts

