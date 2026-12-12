import DUpper
import DStar

noncomputable section
open scoped Classical
namespace Contracts

variable {N : ℕ} {β K : ℝ}

theorem limit_from_below {a b : ℝ}
    (all : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → a - N*ε ≤ b) : a ≤ b := by
  by_contra! h
  let ε := min 1 ((a-b)/(N+1:ℝ))
  have e : 0 < ε := lt_min zero_lt_one (div_pos (sub_pos.mpr h) (by positivity))
  have f := (le_div_iff₀ (show 0 < (N:ℝ)+1 by positivity)).mp
    (min_le_right 1 ((a-b)/(N+1:ℝ)))
  have g : ε*((N:ℝ)+1) ≤ a-b := f
  linarith only [g,e,all ε e (min_le_left _ _)]

theorem lower (hn : 0 < N) (hb : 0 < β) (g : Guarantee N β K) :
    Crossings N β K := by
  intro i hi
  have n : (0:ℝ) < N := by positivity
  have r : (i:ℝ) < N := by exact_mod_cast hi
  obtain ⟨hx,hu,_⟩ := knot_spec n hb (Nat.cast_nonneg i) r
  let x := head N β i
  let u := knot N β i
  have m : (1:ℝ)/(1+β*u) ≤ K*(1/(x+1)) := by
    apply limit_from_below (N:=N)
    intro ε hp he
    have b := Star.bounded hn hx hb hu hp he (fun k => discrete_max n hb i k r)
    have s := g (Star.Team N) (by simp [Star.Team]) _ _ b _ _ (Star.all_work hn hx hb hu hp he)
    rw [Star.profit_all hn hx hb hu hp he] at s
    exact s
  have wx : 0 < x+1 := by linarith [show 0 < x from hx]
  have wu : 0 < 1+β*u := by have : 0 < u := hu; positivity
  change (x+1)/(1+β*u) ≤ K
  rw [← mul_div_assoc,mul_one] at m
  rw [div_le_div_iff₀ wu wx,one_mul] at m
  exact (div_le_iff₀ wu).mpr m

def candidate (N : ℕ) (β : ℝ) : ℝ :=
  if hn : 0 < N then
    ((Finset.range N).image (fun i : ℕ => peak N β i)).max'
      ((Finset.nonempty_range_iff.mpr hn.ne').image _)
  else 1

theorem candidates (hn : 0 < N) : candidate N β ≤ K ↔ Crossings N β K := by
  unfold candidate
  rw [dif_pos hn,Finset.max'_le_iff]
  simp only [Finset.forall_mem_image,Finset.mem_range]
  rfl

theorem at_peak (hn : 0 < N) (β : ℝ) :
    ∃ i : ℕ, i < N ∧ candidate N β = peak N β i := by
  unfold candidate
  rw [dif_pos hn]
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp
    (Finset.max'_mem ((Finset.range N).image (fun i : ℕ => peak N β i))
      ((Finset.nonempty_range_iff.mpr hn.ne').image _))
  exact ⟨i,Finset.mem_range.mp hi,he.symm⟩

theorem formula (hn : 0 < N) (hb : 1 ≤ β) (near : Near N β) :
    Guarantee N β K ↔ candidate N β ≤ K :=
  ⟨fun g => (candidates hn).mpr (lower hn (by linarith) g),
   fun h => wide hn hb near ((candidates hn).mp h)⟩

theorem width_cover (hn : 0 < N) (hb : 1 ≤ β) (hnβ : (N:ℝ) ≤ β) :
    Near N β := by
  have n : (1:ℝ) ≤ N := by exact_mod_cast hn
  have m : (((N+1)/2 : ℕ):ℝ) ≤ N := by exact_mod_cast (show (N+1)/2 ≤ N by omega)
  unfold Near
  rw [sq]
  exact mul_le_mul (m.trans hnβ) (by linarith) (by linarith) (by linarith)

#print axioms lower
#print axioms candidates
#print axioms at_peak
#print axioms formula
#print axioms width_cover
end Contracts

