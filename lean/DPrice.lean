import DOpt

noncomputable section
open scoped Classical
namespace Contracts

variable {N : ℕ} {β γ K : ℝ}

/-- Ratios at population size N+1; omit indeterminate zero over zero. -/
def ratios (N : ℕ) (β : ℝ) : Set ℝ :=
  {v | ∃ (A : Type) (_ : Fintype A), Fintype.card A = N+1 ∧
    ∃ (P : Project A), 0 < P.opt β ∧ P.opt 0 / P.opt β = v}

def price (N : ℕ) (β : ℝ) := sSup (ratios N β)

theorem ratio_one (N : ℕ) (β : ℝ) : 1 ∈ ratios N β := by
  refine ⟨Fin (N+1),inferInstance,Fintype.card_fin _,Project.constant _,?_⟩
  simp only [Project.constant_opt,zero_lt_one,div_one,and_self]

theorem controls (h : Guarantee N β K) :
    K ∈ upperBounds (ratios N β) := by
  rintro _ ⟨A,inst,a,P,hp,rfl⟩
  exact (div_le_iff₀ hp).mpr (P.opt_le fun S p v _ =>
    h A a P _ (P.opt_bounds β) S p v)

theorem price_cap (h : Guarantee N β K) : price N β ≤ K :=
  csSup_le ⟨_,ratio_one N β⟩ fun _ hh => controls h hh

theorem price_valid (hn : 0 < N) (hb : 1 ≤ β) (w : (N:ℝ)-1 ≤ β^2) :
    Guarantee N β (price N β) := by
  have two' := two hn hb w
  have finite : BddAbove (ratios N β) := ⟨_,controls two'⟩
  have k1 : 1 ≤ price N β := le_csSup finite (ratio_one N β)
  intro A inst a P V b S p v
  refine le_trans (b:=price N β*P.opt β) ?_
    (mul_le_mul_of_nonneg_left (P.opt_of_bound (by linarith) b) (by linarith))
  rcases (P.bounds_nonneg (P.opt_bounds β)).eq_or_lt with h|h
  · have u := two' A a P _ (P.opt_bounds β) S p v
    rw [← h,mul_zero] at u ⊢
    exact u
  · have r : P.opt 0 / P.opt β ≤ price N β :=
      le_csSup finite ⟨A,inst,a,P,h,rfl⟩
    exact (P.realize v (β:=0) (.inl rfl)).trans ((div_le_iff₀ h).mp r)

theorem price_exact (hn : 0 < N) (hb : 1 ≤ β) (near : Near N β) :
    price N β = candidate N β :=
  le_antisymm (price_cap ((formula hn hb near).mpr le_rfl))
    ((formula hn hb near).mp (price_valid hn hb (near_width hn near)))

theorem price_lower (hn : 0 < N) (hb : 1 ≤ β) (w : (N:ℝ)-1 ≤ β^2) :
    candidate N β ≤ price N β :=
  (candidates hn).mpr (lower hn (by linarith) (price_valid hn hb w))

theorem price_sandwich (hn : 0 < N) (hb : 1 ≤ β) (hg : 0 < γ)
    (g : γ ≤ β-((N:ℝ)-1)/β) :
    candidate N β ≤ price N β ∧ price N β ≤ candidate N γ := by
  have width : (N:ℝ)-1 ≤ β^2 := by
    rw [sq]
    exact (div_le_iff₀ (show 0 < β by linarith)).mp (by linarith)
  exact ⟨price_lower hn hb width,price_cap (comparison hn hb hg g ((candidates hn).mp le_rfl))⟩

#print axioms ratio_one
#print axioms controls
#print axioms price_cap
#print axioms price_valid
#print axioms price_exact
#print axioms price_lower
#print axioms price_sandwich
end Contracts

