import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section
open scoped Classical
namespace Contracts

/-- The candidate curve for selecting j out of N possible inexpensive agents.
    Here u is the normalized *per-agent* premium. -/
def frame (N β j u : ℝ) := 1 / (1 - j*u) + (1 - j/N) / (1 + β*u)

def radius (N β j : ℝ) :=
  j + (N+1+Real.sqrt ((N+1)^2+4*N*(j+β))) / 2

def knot (N β j : ℝ) := 1 / radius N β j

def head (N β j : ℝ) := (radius N β j - 2*j - 1) / N

def peak (N β j : ℝ) := (head N β j + 1) / (1 + β*knot N β j)

variable {N β j : ℝ}

theorem radius_spec (hn : 0 < N) (hb : 0 < β) (hj : 0 ≤ j) :
    j + N + 1 < radius N β j ∧
      (radius N β j - j) * (radius N β j - j - 1) = N * (radius N β j + β) := by
  have a := Real.sq_sqrt (show 0 ≤ (N+1)^2+4*N*(j+β) by positivity)
  have h : N+1 < Real.sqrt ((N+1)^2+4*N*(j+β)) := by
    have b := Real.sqrt_nonneg ((N+1)^2+4*N*(j+β))
    nlinarith [mul_pos hn (show 0 < j+β by positivity)]
  unfold radius
  constructor
  · linarith
  · nlinarith

theorem knot_spec (hn : 0 < N) (hb : 0 < β) (hj : 0 ≤ j) (jj : j < N) :
    0 < head N β j ∧ 0 < knot N β j ∧ 0 < 1 - (j+1)*knot N β j ∧
    0 < 1 - j*knot N β j := by
  have a := (radius_spec hn hb hj).1
  have hr : 0 < radius N β j := by linarith
  unfold head knot
  refine ⟨div_pos (by linarith) hn,one_div_pos.mpr hr,?_,?_⟩
  · field_simp; linarith
  · field_simp; linarith

theorem contacts (hn : 0 < N) (hb : 0 < β) (hj : 0 ≤ j) (k : ℝ) :
    (head N β j + k/N) * (1 - k*knot N β j) =
      1 + β*knot N β j - (k-j)*(k-j-1)*knot N β j/N := by
  obtain ⟨a,e⟩ := radius_spec hn hb hj
  have hr : 0 < radius N β j := by linarith
  unfold head knot
  field_simp
  nlinarith

theorem frame_eq {u y k : ℝ} (ha : 0 < 1 - k*u) (hd : 0 < 1 + β*u)
    (e : (y+k/N)*(1-k*u) = 1+β*u) :
    frame N β k u = (y+1)/(1+β*u) := by
  unfold frame
  rw [show 1/(1-k*u) = (y+k/N)/(1+β*u) from (div_eq_div_iff ha.ne' hd.ne').mpr
    (by rw [one_mul,e])]
  rw [← add_div]
  congr 1
  ring

theorem meets (hn : 0 < N) (hb : 0 < β) (hj : 0 ≤ j) (jj : j < N) :
    frame N β j (knot N β j) = peak N β j ∧
      frame N β (j+1) (knot N β j) = peak N β j := by
  obtain ⟨_,ku,a,b⟩ := knot_spec hn hb hj jj
  have d : 0 < 1 + β * knot N β j := by positivity
  constructor
  · apply frame_eq b d
    simpa using contacts hn hb hj j
  · apply frame_eq a d
    simpa using contacts hn hb hj (j+1)

/-- The consecutive ties dominate every other integer number of hires. -/
theorem discrete_max (hn : 0 < N) (hb : 0 < β) (i k : ℕ) (hi : (i:ℝ) < N) :
    (head N β i + k/N) * (1 - k*knot N β i) ≤ 1 + β*knot N β i := by
  have ku := (knot_spec hn hb (Nat.cast_nonneg i) hi).2.1
  rw [contacts hn hb (Nat.cast_nonneg i)]
  apply sub_le_self
  have key : 0 ≤ ((k:ℝ)-i)*(k-i-1) := by
    rcases le_or_gt k i with h|h
    · have e : (k:ℝ) ≤ i := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have e : (i:ℝ)+1 ≤ k := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  exact div_nonneg (mul_nonneg key ku.le) hn.le

#print axioms discrete_max
#print axioms radius_spec
#print axioms knot_spec
#print axioms contacts
#print axioms frame_eq
#print axioms meets
end Contracts

