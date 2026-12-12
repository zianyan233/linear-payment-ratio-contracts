import DPrice

noncomputable section
open scoped Classical
namespace Contracts

open Finset
variable {N : ℕ} {β : ℝ}

theorem singletons (hb : 1 ≤ β) : Guarantee N β (N+1) := by
  intro A inst ac P V cap S p vp
  have hv := P.bounds_nonneg cap
  let D := 1-∑ i ∈ S, p i
  change D*P.value S ≤ _
  by_cases h : 0 ≤ D
  swap
  · exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (P.lower S)).trans (by positivity)
  by_cases e : S.Nonempty
  swap
  · refine le_trans ?_ (le_mul_of_one_le_left hv (by simp))
    have h0 := cap S p vp (by simp [Fair,not_nonempty_iff_eq_empty.mp e])
    exact h0
  have aux : ∀ T ⊆ S, T.Nonempty → D * P.value T ≤ (T.card:ℝ)*V := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      intro sub _
      have aa : a ∈ S := sub (mem_insert_self _ _)
      have sg : D*P.value {a} ≤ V := by
        have gt : ({a} : Finset A) ⊆ S := singleton_subset_iff.mpr aa
        have ok := P.retain (q:=p) vp gt (fun i hi => ⟨le_rfl,(vp i (gt hi)).1.2⟩)
        have fr : Fair β {a} p := by
          simpa only [Fair,mem_singleton,forall_eq] using
            le_mul_of_one_le_left (vp a aa).1.1 hb
        refine le_trans ?_ (cap _ _ ok fr)
        unfold D Project.profit
        rw [sum_singleton]
        exact mul_le_mul_of_nonneg_right (sub_le_sub_left
          (Project.single_bound vp (Subset.refl _) aa) _) (P.lower _)
      by_cases non : T.Nonempty
      · have u := P.union_gain (show Disjoint T {a} by simpa)
        rw [union_singleton] at u
        have t := ih (subset_insert _ _ |>.trans sub) non
        rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
        nlinarith only [sg,t,mul_le_mul_of_nonneg_left u h]
      · rw [not_nonempty_iff_eq_empty.mp non]
        change D*P.value {a} ≤ (({a}:Finset A).card:ℝ)*V
        simpa using sg
  have c : (S.card:ℝ) ≤ N+1 := by
    exact_mod_cast (card_le_univ S).trans ac.le
  exact (aux S (Subset.refl _) e).trans (mul_le_mul_of_nonneg_right c hv)

theorem price_valid_all (hb : 1 ≤ β) : Guarantee N β (price N β) := by
  have upper' := singletons (N:=N) hb
  have finite : BddAbove (ratios N β) := ⟨_,controls upper'⟩
  have k1 : 1 ≤ price N β := le_csSup finite (ratio_one N β)
  intro A inst a P V b S p v
  refine le_trans (b:=price N β*P.opt β) ?_
    (mul_le_mul_of_nonneg_left (P.opt_of_bound (by linarith) b) (by linarith))
  rcases (P.bounds_nonneg (P.opt_bounds β)).eq_or_lt with h|h
  · have u := upper' A a P _ (P.opt_bounds β) S p v
    rw [← h,mul_zero] at u ⊢
    exact u
  · have r : P.opt 0 / P.opt β ≤ price N β :=
      le_csSup finite ⟨A,inst,a,P,h,rfl⟩
    exact (P.realize v (β:=0) (.inl rfl)).trans ((div_le_iff₀ h).mp r)

theorem price_lower_all (hn : 0 < N) (hb : 1 ≤ β) :
    candidate N β ≤ price N β :=
  (candidates hn).mpr (lower hn (by linarith) (price_valid_all hb))

#print axioms singletons
#print axioms price_valid_all
#print axioms price_lower_all
end Contracts

