import DMarket

noncomputable section
open scoped Classical
namespace Contracts.Star

open Finset
abbrev Team (N : ℕ) := Option (Fin N)

/-- `none` is the expensive worker; every other worker has the same mass. -/
def mass (N : ℕ) (x : ℝ) (i : Team N) :=
  (if i = none then x else 1/(N:ℝ))/(x+1)

def wage (N : ℕ) (β u ε : ℝ) (i : Team N) :=
  if i = none then β*u/(1+β*u) else ε

variable {N : ℕ} {x β u ε : ℝ}

theorem positive (hn : 0 < N) (hx : 0 < x) (i : Team N) : 0 < mass N x i := by
  unfold mass
  split <;> positivity

theorem normalized (hn : 0 < N) (hx : 0 < x) : ∑ i, mass N x i = 1 := by
  have hp : 0 < x+1 := by positivity
  have np : (0:ℝ) < N := by positivity
  rw [Fintype.sum_option]
  simp only [mass,if_true,reduceCtorEq,if_false,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

theorem wage_range (hb : 0 < β) (hu : 0 < u) (hp : 0 < ε) (he : ε ≤ 1)
    (i : Team N) : wage N β u ε i ∈ Set.Ioc (0:ℝ) 1 := by
  unfold wage
  split
  · exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  · exact ⟨hp,he⟩

section
variable {A : Type} [Fintype A] {m p : A → ℝ}
  (pos : ∀ i, 0 < m i) (total : ∑ i, m i = 1) (rng : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1)

def additive (pos : ∀ i, 0 < m i) (total : ∑ i, m i = 1) (rng : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1) : Project A where
  value T := ∑ i ∈ T, m i
  cost i := p i * m i
  positive i := mul_pos (rng i).1 (pos i)
  lower T := sum_nonneg (fun i _ => (pos i).le)
  upper T := (sum_le_univ_sum_of_nonneg (s:=T)
    (fun i => (pos i).le)).trans total.le
  mono _ _ sub := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (pos i).le)
  dr s t sub i hi := by
    rw [sum_insert hi,sum_insert (fun h => hi (sub h))]
    linarith

theorem marginal {T : Finset A} {i : A} (hi : i ∈ T) :
    (additive pos total rng).value T - (additive pos total rng).value (T.erase i) = m i := by
  exact sub_eq_iff_eq_add'.mpr (sum_erase_add _ _ hi).symm

theorem active : (additive pos total rng).Valid univ p := by
  intro i hi
  obtain ⟨l,h⟩ := rng i
  rw [marginal pos total rng hi]
  exact ⟨⟨l.le,h⟩,le_rfl⟩

theorem active_floor {T : Finset A} {a : A → ℝ} (ok : (additive pos total rng).Valid T a)
    (i : A) (hi : i ∈ T) : p i ≤ a i := by
  have e := (ok i hi).2
  rw [marginal pos total rng hi] at e
  exact le_of_mul_le_mul_right e (pos i)
end

variable (hn : 0 < N) (hx : 0 < x) (hb : 0 < β) (hu : 0 < u)
  (hp : 0 < ε) (he : ε ≤ 1)

def project := additive (positive hn hx) (normalized hn hx) (wage_range hb hu hp he)

theorem all_work : (project hn hx hb hu hp he).Valid univ (wage N β u ε) :=
  active _ _ _

theorem profit_all : (project hn hx hb hu hp he).profit univ (wage N β u ε) = 1/(1+β*u) - N*ε := by
  unfold Project.profit
  change (1 - ∑ i, wage N β u ε i)*(∑ i, mass N x i) = _
  rw [normalized hn hx,Fintype.sum_option]
  simp only [wage,if_true,reduceCtorEq,if_false,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  field_simp
  ring

theorem wage_floor (T : Finset (Team N)) (a : Team N → ℝ) (ok : (project hn hx hb hu hp he).Valid T a)
    (i : Team N) (hi : i ∈ T) : wage N β u ε i ≤ a i :=
  active_floor _ _ _ ok i hi

theorem without (T : Finset (Team N)) (absent : none ∉ T) :
    (project hn hx hb hu hp he).value T = (T.card/(N:ℝ))/(x+1) := by
  change (∑ i ∈ T, mass N x i) = _
  have h : (∑ i ∈ T, mass N x i) = ∑ _i ∈ T, (1/(N:ℝ))/(x+1) := by
    apply sum_congr rfl
    intro i hi
    have e : i ≠ none := fun e => absent (e ▸ hi)
    simp [mass,e]
  rw [h,sum_const,nsmul_eq_mul]
  ring

theorem with_head (T : Finset (Team N)) (present : none ∈ T) :
    (project hn hx hb hu hp he).value T = (x + (T.erase none).card/(N:ℝ))/(x+1) := by
  have h := without hn hx hb hu hp he (T.erase none) (notMem_erase _ _)
  change (∑ i ∈ T.erase none, mass N x i) = _ at h
  change (∑ i ∈ T, mass N x i) = _
  rw [← sum_erase_add T _ present,h,add_div]
  simp [mass,add_comm]

theorem with_cost (T : Finset (Team N)) (a : Team N → ℝ)
    (ok : (project hn hx hb hu hp he).Valid T a)
    (fair : Fair β T a) (present : none ∈ T) :
    (1 - ∑ i ∈ T, a i) ≤ (1 - (T.erase none).card*u)/(1+β*u) := by
  have lower : β*u/(1+β*u) ≤ a none := by
    simpa [wage] using wage_floor hn hx hb hu hp he T a ok none present
  have c : (∑ _i ∈ T.erase none, u/(1+β*u)) ≤ ∑ i ∈ T.erase none, a i := by
    apply sum_le_sum
    intro i hi
    have b := lower.trans (fair none present i (mem_of_mem_erase hi))
    rw [mul_div_assoc] at b
    exact le_of_mul_le_mul_left b hb
  rw [sum_const,nsmul_eq_mul] at c
  rw [← sum_erase_add T _ present]
  refine le_trans (sub_le_sub_left (add_le_add c lower) 1) ?_
  exact le_of_eq (by field_simp; ring)

theorem bounded (test : ∀ k : ℕ, (x + k/(N:ℝ))*(1-k*u) ≤ 1+β*u) :
    (project hn hx hb hu hp he).Bounds β (1/(x+1)) := by
  intro T a ok fair
  unfold Project.profit
  by_cases present : none ∈ T
  · refine (mul_le_mul_of_nonneg_right (with_cost hn hx hb hu hp he T a ok fair present)
      ((project hn hx hb hu hp he).lower _)).trans ?_
    rw [with_head hn hx hb hu hp he T present,div_mul_div_comm]
    have dx : 0 < x+1 := by positivity
    have du : 0 < 1+β*u := by positivity
    rw [div_mul_eq_div_div]
    refine div_le_div_of_nonneg_right ((div_le_one du).mpr ?_) dx.le
    rw [mul_comm]
    exact test _
  · have cost : 0 ≤ ∑ i ∈ T, a i := sum_nonneg (fun i hi => (ok i hi).1.1)
    refine (mul_le_of_le_one_left ((project hn hx hb hu hp he).lower _)
      (sub_le_self 1 cost)).trans ?_
    rw [without hn hx hb hu hp he T present]
    have size := (card_lt_iff_ne_univ T).mpr (fun eq => present (eq.symm ▸ mem_univ none))
    rw [Fintype.card_option,Fintype.card_fin] at size
    have bound : (T.card:ℝ) ≤ N := by exact_mod_cast (show T.card ≤ N by omega)
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr bound) (by positivity)

#print axioms bounded
#print axioms with_head
#print axioms with_cost
#print axioms normalized
#print axioms all_work
#print axioms profit_all
#print axioms wage_floor
end Contracts.Star

