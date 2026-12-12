import DSample

noncomputable section
open scoped Classical
namespace Contracts.Project

open Finset
variable {A : Type} {N : ℕ} {β M m V : ℝ} {P : Project A} {H B S : Finset A}
  {p : A → ℝ}

theorem floor_offer (cap : P.Bounds β V) (vp : P.Valid S p) (hb : 1 ≤ β)
    {T : Finset A} (sub : T ⊆ S) {z : ℝ} (zu : z ≤ 1) (upper : ∀ i ∈ T, p i ≤ z) :
    P.profit T (fun i => max (p i) (z/β)) ≤ V := by
  have bp : 0 < β := by linarith
  have uu : z/β ≤ 1 := (div_le_one bp).mpr (zu.trans hb)
  refine cap _ _ (P.retain vp sub ?_) ?_
  · intro i hi
    exact ⟨le_max_left _ _,max_le (vp i (sub hi)).1.2 uu⟩
  · intro i hi j hj
    have mz := (vp i (sub hi)).1.1.trans (upper i hi)
    have zh := div_le_self mz hb
    exact (max_le (upper i hi) zh).trans ((div_le_iff₀' bp).mp (le_max_right _ _))

theorem single_bound (vp : P.Valid S p) {T : Finset A} (sub : T ⊆ S)
    {a : A} (ma : a ∈ T) : p a ≤ ∑ i ∈ T, p i :=
  single_le_sum (f:=p) (fun i hi => (vp i (sub hi)).1.1) ma

/-- The maximum-paid member of the inexpensive group need not be lifted. -/
theorem light_cost (hb : 1 ≤ β) (vp : P.Valid S p) (sub : B ⊆ S)
    (size : B.card ≤ N) (a : A) (ma : a ∈ B) :
    (∑ i ∈ B, max (p i) (p a/β)) ≤ (∑ i ∈ B, p i) + ((N:ℝ)-1)*(p a/β) := by
  have bp : 0 < β := by linarith
  have pa := (vp a (sub ma)).1.1
  have pd : 0 ≤ p a/β := div_nonneg pa bp.le
  have eq : max (p a) (p a/β) = p a := max_eq_left (div_le_self pa hb)
  have count : ((B.erase a).card:ℝ) ≤ (N:ℝ)-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (card_erase_add_one ma).le.trans size
  have r : (∑ i ∈ B.erase a, max (p i) (p a/β)) ≤
      ∑ i ∈ B.erase a, (p i + p a/β) := by
    apply sum_le_sum
    intro i hi
    have hp := (vp i (sub (mem_of_mem_erase hi))).1.1
    exact max_le (le_add_of_nonneg_right pd) (le_add_of_nonneg_left hp)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at r
  rw [← sum_erase_add B _ ma,← sum_erase_add B p ma,eq]
  linarith [mul_le_mul_of_nonneg_right count pd]

theorem light_offer (hb : 1 ≤ β) (vp : P.Valid S p) (cap : P.Bounds β V)
    (dis : Disjoint H B) (join : H ∪ B = S) (size : B.card ≤ N)
    (a : A) (ma : a ∈ B) (top : ∀ i ∈ B, p i ≤ p a)
    (big : M ≤ ∑ i ∈ H, p i)
    (sl : 0 ≤ 1 - (∑ i ∈ S, p i) + (M - ((N:ℝ)-1)*(p a/β))) :
    (1 - (∑ i ∈ S, p i) + (M - ((N:ℝ)-1)*(p a/β))) * (P.value S - P.value H) ≤ V := by
  have bs : B ⊆ S := join ▸ subset_union_right
  have cap' := floor_offer cap vp hb bs (vp a (bs ma)).1.2 top
  have cost := light_cost hb vp bs size a ma
  have total : (∑ i ∈ S, p i) = (∑ i ∈ H, p i) + ∑ i ∈ B, p i := by
    rw [← join,sum_union dis]
  have r := P.union_gain dis
  rw [join] at r
  unfold profit at cap'
  exact (mul_le_mul_of_nonneg_left r sl).trans
    ((mul_le_mul_of_nonneg_right (by linarith only [cost,total,big]) (P.lower B)).trans cap')

/-- Raise at most j cheap agents to the premium paid alongside the entire
    expensive group. Unselected cheap agents do not receive a payment. -/
theorem mixed_offer (hn : 0 < N) (hb : 1 ≤ β) (vp : P.Valid S p) (cap : P.Bounds β V)
    (dis : Disjoint H B) (join : H ∪ B = S) (size : B.card ≤ N)
    (mp : 0 ≤ M) (mu : M ≤ 1) (mt : ∀ i ∈ S, p i ≤ M)
    (lo : ∀ i ∈ B, p i ≤ M/β) (hi : ∀ i ∈ H, M/β ≤ p i)
    {j : ℕ} (sj : j ≤ N) {z : ℝ} (zp : 0 ≤ z)
    (sl : z ≤ 1 - (∑ i ∈ H, p i) - j*(M/β)) :
    z * (P.value S - (1 - j/(N:ℝ))*(P.value S - P.value H)) ≤ V := by
  obtain ⟨F,fs,fc,worth⟩ := P.sample dis N j size sj
  have hfs : H ∪ F ⊆ S := by rw [← join]; exact union_subset_union (by exact subset_rfl) fs
  have cap' := floor_offer cap vp hb hfs mu (fun i iF => mt i (hfs iF))
  have cost : (∑ i ∈ H ∪ F, max (p i) (M/β)) =
      (∑ i ∈ H, p i) + F.card * (M/β) := by
    rw [sum_union (dis.mono_right fs)]
    congr 1
    · exact sum_congr rfl (fun i h => max_eq_left (hi i h))
    · rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl (fun i h => max_eq_right (lo i (fs h)))
  have bp : 0 < β := by linarith
  have cut := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr fc : (F.card:ℝ) ≤ j)
    (div_nonneg mp bp.le)
  unfold profit at cap'
  rw [cost] at cap'
  have val : P.value S - (1 - j/(N:ℝ))*(P.value S - P.value H) ≤ P.value (H ∪ F) := by
    rw [join] at worth
    have np : (0:ℝ) < N := by positivity
    field_simp
    linarith only [worth]
  exact (mul_le_mul_of_nonneg_left val zp).trans
    ((mul_le_mul_of_nonneg_right (by linarith only [sl,cut]) (P.lower _)).trans cap')

#print axioms mixed_offer
#print axioms floor_offer
#print axioms light_cost
#print axioms light_offer
end Contracts.Project

