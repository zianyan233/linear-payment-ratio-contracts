import DShape
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open scoped Classical
namespace Contracts

def critical (b z : ℝ) := z^4 - z^3 - b*z - b - b^2

def level (b w : ℝ) := (1 + 2*w - w^2 + b) * (1 - b/w^2)

def atGrid (d b a : ℝ) := (1+d+Real.sqrt ((1+d)^2+4*(a+b))) / 2

def profile (d b a : ℝ) :=
  (atGrid d b a - a - d + 1) / (1 + b/(a+atGrid d b a))

variable {b z w a : ℝ}

theorem critical_exists (hb : 0 < b) : ∃ z, 1 < z ∧ critical b z = 0 := by
  have c : Continuous (critical b) := by unfold critical; fun_prop
  have l : critical b 1 < 0 := by unfold critical; nlinarith
  have r : 0 < critical b (2+b) := by
    rw [show critical b (2+b) = b^4 + 7*b^3 + 16*b^2 + 17*b + 8 by unfold critical; ring]
    positivity
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2+b by linarith)
    c.continuousOn (show 0 ∈ Set.Icc _ _ from ⟨l.le,r.le⟩)
  refine ⟨z,lt_of_le_of_ne hz.1 ?_,eq⟩
  intro e
  rw [← e] at eq
  exact l.ne eq

theorem critical_share (hb : 0 < b) (hz : 1 < z) (hc : critical b z = 0) :
    0 < z^2-z-b ∧ z^2-z-b < 1/2 ∧ z^2-z-b = b/(z^2+b) := by
  have e : (z^2-z-b)*(z^2+b) = b := by
    unfold critical at hc
    linear_combination hc
  have e' : z^2-z-b = b/(z^2+b) := (eq_div_iff (by positivity)).mpr e
  have a : 0 < z^2-z-b := e'.symm ▸ (show 0 < b/(z^2+b) by positivity)
  refine ⟨a,?_,e'⟩
  rw [e',div_lt_iff₀ (by positivity)]
  linarith

theorem certificate (hb : 0 < b) (hz : 1 < z) (hc : critical b z = 0)
    (hw : 0 < w) : level b w ≤ level b z ∧ (level b w = level b z → w = z) := by
  have zp : 0 < z := by linarith
  have e : z^2*w^2*(level b z-level b w) =
      (w-z)^2*(z^2*w^2+(2*z-2)*w*z^2+b+b^2) := by
    unfold level critical at *
    field_simp
    linear_combination 2*w*(w-z)*hc
  have f : 0 < z^2*w^2+(2*z-2)*w*z^2+b+b^2 := by
    have : 0 < 2*z-2 := by linarith
    positivity
  constructor
  · by_contra! h
    exact (mul_neg_of_pos_of_neg (by positivity : 0 < z^2*w^2)
      (sub_neg.mpr h)).not_ge (e.symm ▸ mul_nonneg (sq_nonneg _) f.le)
  · intro h
    by_contra eq
    rw [h,sub_self,mul_zero] at e
    exact (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr eq)) f).ne e

theorem critical_unique (hb : 0 < b) (hz : 1 < z) (hc : critical b z = 0)
    (hw : 1 < w) (hd : critical b w = 0) : w = z := by
  obtain ⟨le,eq⟩ := certificate hb hz hc (show 0 < w by linarith)
  exact eq (le_antisymm le (certificate hb hw hd (show 0 < z by linarith)).1)

theorem on_curve (hb : 0 < b) (ha : 0 ≤ a) :
    1 < atGrid 0 b a ∧ (atGrid 0 b a)^2-atGrid 0 b a-b = a := by
  have e := Real.sq_sqrt (show 0 ≤ (1+(0:ℝ))^2+4*(a+b) by positivity)
  have h := Real.sqrt_nonneg ((1+(0:ℝ))^2+4*(a+b))
  unfold atGrid
  simp only [add_zero,one_pow] at e h ⊢
  constructor
  · have g : 1 < Real.sqrt (1+4*(a+b)) := by nlinarith
    linarith
  · linear_combination e/4

theorem as_level (hb : 0 < b) (ha : 0 ≤ a) (hw : 1 < w) (e : w^2-w-b = a)
    (q : atGrid 0 b a = w) : profile 0 b a = level b w := by
  have h : a+w = w^2-b := by linarith
  have wp : 0 < w := by linarith
  have hp : 0 < a+w := by linarith
  unfold profile level
  rw [q,div_eq_mul_inv]
  rw [show (1+b/(a+w))⁻¹ = 1-b/w^2 by field_simp; nlinarith]
  congr 1
  linarith

theorem limit_upper (hb : 0 < b) (hz : 1 < z) (hc : critical b z = 0)
    (ha : 0 ≤ a) : profile 0 b a ≤ level b z := by
  obtain ⟨h,e⟩ := on_curve hb ha
  rw [as_level hb ha h e rfl]
  exact (certificate hb hz hc (by linarith : 0 < atGrid 0 b a)).1

theorem limit_contact (hb : 0 < b) (hz : 1 < z) (hc : critical b z = 0) :
    profile 0 b (z^2-z-b) = level b z := by
  have ha := (critical_share hb hz hc).1.le
  obtain ⟨h,e⟩ := on_curve hb ha
  apply as_level hb ha hz rfl
  have r : 0 < atGrid 0 b (z^2-z-b) + z - 1 := by linarith
  exact (mul_eq_zero.mp (show (atGrid 0 b (z^2-z-b)-z)*(atGrid 0 b (z^2-z-b)+z-1) = 0
    by nlinarith)).resolve_right r.ne' |> sub_eq_zero.mp

#print axioms critical_exists
#print axioms critical_share
#print axioms certificate
#print axioms critical_unique
#print axioms limit_upper
#print axioms limit_contact
end Contracts

