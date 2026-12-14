import Mathlib

def wishpool_target_prop : Prop := (
∀ η : ℝ, 0 < η →
  Filter.Tendsto (fun n : ℕ =>
    let rootFraction (s : Fin (n + 1) → Bool) : ℝ :=
      let P : Polynomial ℂ :=
        Finset.sum Finset.univ (fun k : Fin (n + 1) =>
          Polynomial.monomial k.val (if s k then (1 : ℂ) else -1))
      let inDisk : ℂ → Prop := fun z => z ∈ Metric.ball 0 1
      let roots := @Multiset.filter ℂ inDisk
        (fun z => Classical.propDecidable (inDisk z)) P.roots
      (roots.card : ℝ) / (n : ℝ)
    let bad : (Fin (n + 1) → Bool) → Prop :=
      fun s => η ≤ abs (rootFraction s - (1 / 2 : ℝ))
    let badSigns := @Finset.filter (Fin (n + 1) → Bool) bad
      (fun s => Classical.propDecidable (bad s)) Finset.univ
    (badSigns.card : ℝ) / ((2 : ℝ) ^ (n + 1)))
    Filter.atTop (nhds (0 : ℝ))
)
