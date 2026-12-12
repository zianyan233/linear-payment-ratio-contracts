import DMarket

noncomputable section
open scoped Classical
namespace Contracts.Project

open Finset
variable {A : Type} (P : Project A) {B H : Finset A}

theorem union_gain (dis : Disjoint H B) :
    P.value (H ∪ B) - P.value H ≤ P.value B := by
  induction B using Finset.induction_on with
  | empty =>
    simpa using P.lower ∅
  | @insert i B hi ih =>
    rw [disjoint_insert_right] at dis
    have d := P.dr (subset_union_right (s₁:=H) (s₂:=B)) i (by simp [dis.1,hi])
    rw [union_insert]
    linarith [ih dis.2]

theorem gain_from_best (dis : Disjoint H B) {v : ℝ}
    (ub : ∀ i ∈ B, P.value (insert i H) - P.value H ≤ v) :
    P.value (H ∪ B) - P.value H ≤ B.card * v := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    rw [disjoint_insert_right] at dis
    have d := P.dr (subset_union_left (s₁:=H) (s₂:=B)) i (by simp [dis.1,hi])
    have r := ih dis.2 (fun j hj => ub _ (mem_insert_of_mem hj))
    have s := ub _ (mem_insert_self _ _)
    rw [union_insert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    linarith

/-- Padding the available count to N is allowed. -/
theorem sample (dis : Disjoint H B) (N j : ℕ) (cnt : B.card ≤ N) (small : j ≤ N) :
    ∃ F ⊆ B, F.card ≤ j ∧
      (j:ℝ)*(P.value (H ∪ B)-P.value H) ≤ (N:ℝ)*(P.value (H ∪ F)-P.value H) := by
  induction j generalizing N B H with
  | zero =>
    refine ⟨∅,empty_subset _,by simp,by simp⟩
  | succ j ih =>
    cases N with
    | zero => omega
    | succ N =>
      by_cases e : B.Nonempty
      · obtain ⟨i,hi,best⟩ := B.exists_max_image (fun x => P.value (insert x H)-P.value H) e
        have step := P.gain_from_best dis best
        have nonneg := sub_nonneg.mpr (P.mono (subset_insert i H))
        have t := step.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cnt) nonneg)
        have d' : Disjoint (insert i H) (B.erase i) := by
          rw [disjoint_insert_left]
          exact ⟨notMem_erase _ _,dis.mono_right (erase_subset _ _)⟩
        have size := card_erase_add_one hi
        obtain ⟨F,fs,fc,sub⟩ := ih d' N (by omega) (by omega)
        rw [insert_union,← union_insert,insert_erase hi,insert_union,← union_insert] at sub
        refine ⟨insert i F,insert_subset hi (fs.trans (erase_subset _ _)),
          (card_insert_le _ _).trans (Nat.succ_le_succ fc),?_⟩
        rw [Nat.cast_succ] at t
        rw [Nat.cast_succ,Nat.cast_succ]
        have r : P.value (H ∪ B) - P.value H ≤
            P.value (H ∪ insert i F) - P.value H +
            (N:ℝ)*(P.value (insert i H) - P.value H) := by
          have t' := P.mono (show insert i H ⊆ H ∪ insert i F by
            rw [union_insert,← insert_union]; exact subset_union_left)
          linarith
        by_cases nz : N = 0
        · have jz : j = 0 := by omega
          simp only [nz,jz,Nat.cast_zero,zero_mul,zero_add,one_mul,add_zero] at r ⊢
          exact r
        have np : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero nz
        have nj : (j:ℝ) ≤ N := by exact_mod_cast Nat.le_of_succ_le_succ small
        apply le_of_mul_le_mul_left _ np
        linarith only [mul_le_mul_of_nonneg_left sub
          (show (0:ℝ) ≤ (N:ℝ)+1 by positivity),
          mul_le_mul_of_nonneg_left t (sub_nonneg.mpr nj)]
      · rw [not_nonempty_iff_eq_empty.mp e]
        exact ⟨∅,empty_subset _,by simp,by simp⟩

#print axioms union_gain
#print axioms gain_from_best
#print axioms sample
end Contracts.Project

