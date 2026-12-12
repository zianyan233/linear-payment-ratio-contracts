import DFinite

noncomputable section
open scoped Classical
namespace Contracts.Project

variable {A : Type} [Fintype A] (P : Project A)
variable {S : Finset A} {p : A → ℝ} {β V : ℝ}

/-- The principal pays every contracted agent whenever the project succeeds. -/
def realized (T : Finset A) (q : A → ℝ) :=
  (1 - ∑ i, q i) * P.value T

theorem trim (h : P.Outcome S p) :
    P.realized S p ≤ P.profit S p := by
  unfold realized profit
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => (h.1 i).1)) _) (P.lower S)

theorem realized_pay : P.realized S (pay S p) = P.profit S p := by
  simp [realized,pay,profit,Finset.sum_ite_mem]

/-- The special argument 0 is used only to switch off the fairness restriction. -/
def values (b : ℝ) : Set ℝ :=
  {v | ∃ T q, P.Outcome T q ∧ (b = 0 ∨ Fair b T q) ∧ P.realized T q = v}

def opt (b : ℝ) := sSup (P.values b)

theorem hit (vp : P.Valid S p) (h : β = 0 ∨ Fair β S p) :
    P.profit S p ∈ P.values β := by
  refine ⟨S,pay S p,P.canonical vp,?_,P.realized_pay⟩
  refine h.imp_right ?_
  intro f i hi j hj
  simpa only [pay,if_pos hi,if_pos hj] using f i hi j hj

theorem idle (b : ℝ) : P.value ∅ ∈ P.values b := by
  simpa [profit] using P.hit (S:=∅) (p:=fun _ => 0) (β:=b)
    (by simp [Valid]) (.inr (by simp [Fair]))

theorem feasible_cap (b : ℝ) : (1:ℝ) ∈ upperBounds (P.values b) := by
  rintro _ ⟨S,p,h,_,rfl⟩
  have t : 0 ≤ ∑ i, p i := Finset.sum_nonneg (fun i _ => (h.1 i).1)
  unfold realized
  exact (mul_le_of_le_one_left (P.lower S) (by linarith)).trans (P.upper S)

theorem realize (vp : P.Valid S p) (h : β = 0 ∨ Fair β S p) :
    P.profit S p ≤ P.opt β :=
  le_csSup ⟨_,P.feasible_cap β⟩ (P.hit vp h)

theorem opt_bounds (b : ℝ) : P.Bounds b (P.opt b) :=
  fun _ _ vp f => P.realize vp (.inr f)

theorem opt_idle (b : ℝ) : P.value ∅ ≤ P.opt b :=
  le_csSup ⟨_,P.feasible_cap b⟩ (P.idle b)

theorem opt_cap (b : ℝ) : P.opt b ≤ 1 :=
  csSup_le ⟨_,P.idle b⟩ fun _ h => P.feasible_cap b h

theorem opt_le (test : ∀ T q, P.Valid T q → (β = 0 ∨ Fair β T q) → P.profit T q ≤ V) :
    P.opt β ≤ V := by
  refine csSup_le ⟨_,P.idle β⟩ ?_
  rintro _ ⟨T,q,h,f,rfl⟩
  exact (P.trim h).trans (test T q h.2.1 f)

theorem opt_of_bound (hb : 0 < β) (b : P.Bounds β V) : P.opt β ≤ V :=
  P.opt_le fun T q v h => b T q v (h.resolve_left hb.ne')

def constant (A : Type) : Project A where
  cost := fun _ => 1
  value := fun _ => 1
  positive := fun _ => zero_lt_one
  lower := fun _ => zero_le_one
  upper := fun _ => le_rfl
  mono := fun _ _ _ => le_rfl
  dr := fun _ _ _ _ _ => le_rfl

theorem constant_opt (b : ℝ) : (constant A).opt b = 1 :=
  le_antisymm ((constant A).opt_cap b) ((constant A).opt_idle b)

#print axioms trim
#print axioms realized_pay
#print axioms hit
#print axioms realize
#print axioms opt_bounds
#print axioms opt_le
#print axioms constant_opt
end Contracts.Project

