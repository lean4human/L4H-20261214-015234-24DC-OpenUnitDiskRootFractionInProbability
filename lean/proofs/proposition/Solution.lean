import Target
import KitamuraClosed
import ReciprocalRoots

open Filter
open scoped Topology Classical

/-- A closed-disk weak law on the same sign cube implies the frozen strict-disk target. -/
private theorem weak_open_of_closed
    (h : ∀ η : ℝ, 0 < η → Filter.Tendsto (littlewoodTail closedRootCount η)
      Filter.atTop (nhds (0:ℝ))) :
    wishpool_target_prop := by
  intro η hη
  change Filter.Tendsto (littlewoodTail strictRootCount η) Filter.atTop (nhds (0:ℝ))
  apply (h η hη).congr'
  filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with n hn
  exact (littlewood_open_closed_tail hn η).symm

private theorem kitamura_poly {n : ℕ} (s : Fin (n+1) → Bool) :
    E522.polyPM s = littlewoodPoly s := by
  unfold E522.polyPM littlewoodPoly
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> simp [E522.sgn]

private theorem kitamura_closed_count {n : ℕ} (s : Fin (n+1) → Bool) :
    E522.rootCountPM s = closedRootCount (littlewoodPoly s) := by
  rw [E522.rootCountPM, kitamura_poly, Multiset.countP_eq_card_filter]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  apply weak_open_of_closed
  intro η hη
  have hL := E522.complete_convergencePM η hη
  apply squeeze_zero (fun n => by unfold littlewoodTail; positivity) _ hL.tendsto_atTop_zero
  intro n
  change E522.cubeProb (n+1) (fun s =>
    η ≤ |(closedRootCount (littlewoodPoly s):ℝ) / n - 1/2|) ≤ _
  apply E522.cubeProb_mono
  intro s hs
  rw [kitamura_closed_count]
  have he : (2 * closedRootCount (littlewoodPoly s) : ℝ) / (n:ℝ) - 1 =
      2 * ((closedRootCount (littlewoodPoly s):ℝ) / (n:ℝ) - 1/2) := by ring
  rw [he, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith
