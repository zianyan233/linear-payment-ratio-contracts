import DLevy
import DOffers

noncomputable section
open scoped Classical
namespace Contracts

open Finset
variable {N : ℕ} {β γ K : ℝ}

/-- The transfer theorem applies to every feasible active team, not just an
    optimizer. Therefore no existence or uniqueness assumption is required. -/
theorem upper (hn : 0 < N) (hb : 1 ≤ β) (hg : 0 < γ) (hk : 1 ≤ K)
    (width : (N:ℝ)-1 ≤ β^2) (menu : Menu N β γ K) : Guarantee N β K := by
  intro A fa ac P V bound S p vp
  have hv := P.bounds_nonneg bound
  have vk := le_mul_of_one_le_left hv hk
  have bp : 0 < β := by linarith
  by_cases sp : 0 < 1 - ∑ i ∈ S, p i
  swap
  · exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp sp) (P.lower S)).trans (hv.trans vk)
  by_cases fair : Fair β S p
  · exact (bound S p vp fair).trans vk
  have se : S.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e] at fair
    simp [Fair] at fair
  obtain ⟨a,ha,top⟩ := S.exists_max_image p se
  let M := p a
  have ma : 0 ≤ M := (vp a ha).1.1
  let B := S.filter (fun i => p i < M/β)
  let H := S \ B
  have bs : B ⊆ S := filter_subset _ _
  have dis : Disjoint H B := sdiff_disjoint
  have join : H ∪ B = S := sdiff_union_of_subset bs
  have hs : H ⊆ S := sdiff_subset
  have ahi : a ∈ H := mem_sdiff.mpr ⟨ha,fun h =>
    (div_le_self ma hb).not_gt (mem_filter.mp h).2⟩
  have hi : ∀ i ∈ H, M/β ≤ p i := by
    intro i h
    obtain ⟨hi',ng⟩ := mem_sdiff.mp h
    exact not_lt.mp fun l => ng (mem_filter.mpr ⟨hi',l⟩)
  have lo : ∀ i ∈ B, p i ≤ M/β := fun _ i => (mem_filter.mp i).2.le
  have cnt : B.card ≤ N := by
    have s := card_le_univ S
    have d : H.card + B.card = S.card := card_sdiff_add_card_eq_card bs
    have a0 : 0 < H.card := card_pos.mpr ⟨a,ahi⟩
    omega
  have bn : B.Nonempty := by
    by_contra emp
    have eq := not_nonempty_iff_eq_empty.mp emp
    rw [eq,union_empty] at join
    apply fair
    intro i ii j jj
    exact (top i ii).trans ((div_le_iff₀' bp).mp (hi j (join.symm ▸ jj)))
  obtain ⟨b,mb,bt⟩ := B.exists_max_image p bn
  let s := M - levy N β (p b)
  let D := 1 - ∑ i ∈ S, p i
  have sd : 0 ≤ s := sub_nonneg.mpr (covered_levy hn bp width ma (lo b mb))
  let u := s/(γ*D)
  have pu : 0 ≤ u := div_nonneg sd (mul_pos hg sp).le
  obtain ⟨j,sj,fit,gate⟩ := menu u pu
  have cm := Project.single_bound vp hs ahi
  have l := Project.light_offer hb vp bound dis join cnt b mb bt cm (add_nonneg sp.le sd)
  have L : (1 + γ*u)*(D*(P.value S - P.value H)) ≤ V := by
    rw [← mul_assoc,show (1+γ*u)*D = D+s by
      have pd : 0 < D := sp
      unfold u
      field_simp]
    exact l
  have h' := charge hn bp hg (vp b (bs mb)).1.1 (lo b mb)
    (Project.single_bound vp bs mb) gate sp
  have h : (1 - j*u)*D ≤ 1 - (∑ i ∈ H, p i) - j*(M/β) := by
    refine h'.trans ?_
    rw [← join,sum_union dis]
    exact le_of_eq (by ring)
  have z := Project.mixed_offer hn hb vp bound dis join cnt ma (vp a ha).1.2
    top lo hi sj (mul_pos fit.1 sp).le h
  apply blend hn hg pu hv sj fit L
  unfold Project.profit
  change (1 - j*u)*(D*P.value S - (1 - j/(N:ℝ))*(D*(P.value S-P.value H))) ≤ V
  convert z using 1
  ring

theorem two (hn : 0 < N) (hb : 1 ≤ β) (width : (N:ℝ)-1 ≤ β^2) :
    Guarantee N β 2 := by
  apply upper hn hb (show 0 < β by linarith) (by norm_num) width
  intro u hu
  refine ⟨0,Nat.zero_le _,⟨by simp,?_⟩,.inl ⟨rfl,by simp [sq_nonneg]⟩⟩
  have a : 1 ≤ 1+β*u := by nlinarith
  simp only [frame,Nat.cast_zero,zero_mul,sub_zero,zero_div,div_one]
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) a]

theorem wide (hn : 0 < N) (hb : 1 ≤ β) (near : Near N β) (p : Crossings N β K) :
    Guarantee N β K := by
  have bp : 0 < β := by linarith
  exact upper hn hb bp (cross_floor hn bp p) (near_width hn near) (near_menu hn bp near p)

theorem comparison (hn : 0 < N) (hb : 1 ≤ β) (hg : 0 < γ)
    (r : γ ≤ β-((N:ℝ)-1)/β) (p : Crossings N γ K) :
    Guarantee N β K := by
  have bp : 0 < β := by linarith
  have t : ((N:ℝ)-1)/β ≤ β := by linarith
  have width : (N:ℝ)-1 ≤ β^2 := by rw [sq]; exact (div_le_iff₀ bp).mp t
  exact upper hn hb hg (cross_floor hn hg p) width (reduced_menu hn hg r p)

#print axioms two
#print axioms wide
#print axioms comparison
#print axioms upper
end Contracts

