import DShape

noncomputable section
open scoped Classical
namespace Contracts

/-- One public project, binary effort, positive costs. No normalization at ∅. -/
structure Project (A : Type) where
  value : Finset A → ℝ
  cost : A → ℝ
  positive : ∀ i, 0 < cost i
  lower : ∀ s, 0 ≤ value s
  upper : ∀ s, value s ≤ 1
  mono : ∀ ⦃s t⦄, s ⊆ t → value s ≤ value t
  dr : ∀ ⦃s t : Finset A⦄, s ⊆ t → ∀ i ∉ t,
    value (insert i t) - value t ≤ value (insert i s) - value s

variable {A : Type}

def Fair (β : ℝ) (S : Finset A) (p : A → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, p i ≤ β * p j

namespace Project
variable (P : Project A)

/-- Only active transfers are charged here. All inactive transfers can be set to zero. -/
def Valid (S : Finset A) (p : A → ℝ) :=
  ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1 ∧ P.cost i ≤ p i * (P.value S - P.value (S.erase i))

def profit (S : Finset A) (p : A → ℝ) := (1 - ∑ i ∈ S, p i) * P.value S

def Bounds (β V : ℝ) :=
  ∀ (T : Finset A) (q : A → ℝ), P.Valid T q → Fair β T q → P.profit T q ≤ V

variable {S T : Finset A} {p q : A → ℝ}

/-- The active incentive constraints survive deletion of other participants
    and increasing the surviving participants' success payments. -/
theorem retain (vp : P.Valid S p) (st : T ⊆ S)
    (inc : ∀ i ∈ T, p i ≤ q i ∧ q i ≤ 1) : P.Valid T q := by
  intro i hi
  have hd := P.dr (Finset.erase_subset_erase i st) i (Finset.notMem_erase _ _)
  rw [Finset.insert_erase (st hi),Finset.insert_erase hi] at hd
  obtain ⟨⟨hn,_⟩,h⟩ := vp _ (st hi)
  obtain ⟨il,iu⟩ := inc i hi
  exact ⟨⟨hn.trans il,iu⟩,h.trans (mul_le_mul il hd (sub_nonneg.mpr
    (P.mono (Finset.erase_subset _ _))) (hn.trans il))⟩

theorem zero_nonworkers (i : A) (hi : i ∉ S) :
    (if i ∈ S then p i else 0) * (P.value (insert i S) - P.value S) < P.cost i := by
  simpa only [if_neg hi,zero_mul] using P.positive i

def pay (S : Finset A) (p : A → ℝ) (i : A) := if i ∈ S then p i else 0

/-- An indifferent agent works; shirkers must strictly prefer not working. -/
def Outcome (T : Finset A) (a : A → ℝ) :=
  (∀ i, a i ∈ Set.Icc (0:ℝ) 1) ∧ P.Valid T a ∧
    ∀ i ∉ T, a i * (P.value (insert i T) - P.value T) < P.cost i

theorem canonical (vp : P.Valid S p) : P.Outcome S (pay S p) := by
  refine ⟨?_,?_,fun i hi => P.zero_nonworkers i hi⟩
  · intro i
    by_cases hi : i ∈ S
    · simpa [pay,hi] using (vp i hi).1
    · simp [pay,hi]
  · intro i hi
    simpa [pay,hi] using vp i hi

theorem sole_outcome (vp : P.Valid S p) (other : P.Outcome T (pay S p)) : T = S := by
  have ts : T ⊆ S := by
    intro i hi
    by_contra hn
    have f := (other.2.1 i hi).2
    simp only [pay,if_neg hn,zero_mul] at f
    exact (P.positive i).not_ge f
  refine Finset.Subset.antisymm ts ?_
  intro i hi
  by_contra hn
  have ts' : T ⊆ S.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun eq => hn (eq ▸ hj),ts hj⟩
  have d := P.dr ts' i (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hi] at d
  have f := other.2.2 i hn
  rw [pay,if_pos hi] at f
  exact (not_le_of_gt f) ((vp i hi).2.trans (mul_le_mul_of_nonneg_left d (vp i hi).1.1))

theorem bounds_nonneg {β V : ℝ} (b : P.Bounds β V) : 0 ≤ V := by
  have e := b ∅ (fun _ => 0) (by simp [Valid]) (by simp [Fair])
  exact (P.lower ∅).trans (by simpa [profit] using e : P.value ∅ ≤ V)
end Project

/-- Universal comparison to every upper bound for the fair contracts.
    Equivalently, OPT ≤ K·OPT_fair when K is nonnegative. -/
def Guarantee (N : ℕ) (β K : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A], Fintype.card A = N+1 → ∀ (P : Project A) (V : ℝ),
    P.Bounds β V → ∀ (S : Finset A) (p : A → ℝ), P.Valid S p → P.profit S p ≤ K*V

#print axioms Project.retain
#print axioms Project.canonical
#print axioms Project.sole_outcome
#print axioms Project.bounds_nonneg
end Contracts

