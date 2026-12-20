import Mathlib

open Polynomial
open scoped Classical

private theorem reverse_linear (a : ℂ) :
    (X - C a).reverse = 1 - C a * X := by
  ext i
  rw [coeff_reverse, natDegree_X_sub_C]
  rcases i with _ | _ | i
  · rw [revAt_le (by decide : 0 ≤ 1)]
    norm_num [coeff_sub, coeff_X, coeff_C, coeff_one]
  · rw [revAt_le (by decide : 1 ≤ 1)]
    norm_num [coeff_sub, coeff_X, coeff_C, coeff_one, coeff_mul_X]
  · have hr : revAt 1 (i + 1 + 1) = i + 1 + 1 := by
      change (if i + 1 + 1 ≤ 1 then 1 - (i + 1 + 1) else i + 1 + 1) = _
      rw [ite_eq_right (by omega)]
    rw [hr]
    simp [coeff_sub, coeff_X, coeff_one, coeff_mul_X]

private theorem reverse_linear_roots (a : ℂ) (ha : a ≠ 0) :
    (X - C a).reverse.roots = {a⁻¹} := by
  rw [reverse_linear]
  have he : 1 - C a * X = C (-a) * (X - C a⁻¹) := by
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ ha, C_neg, C_neg, C_1]
    ring
  rw [he, roots_C_mul _ (neg_ne_zero.mpr ha), roots_X_sub_C]

private theorem reverse_split_roots (s : Multiset ℂ) (hs : ∀ a ∈ s, a ≠ 0) :
    ((s.map fun a => X - C a).prod).reverse.roots = s.map Inv.inv := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rw [show (1 : ℂ[X]).reverse = 1 by rw [← C_1, reverse_C], roots_one]
    rfl
  | cons a s ih =>
    have hA : a ≠ 0 := hs a (by simp)
    have hS := ih (fun z hz => hs z (by simp [hz]))
    have hprod : (s.map fun z => X - C z).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro hz
      obtain ⟨z,_,he⟩ := Multiset.mem_map.mp hz
      exact X_sub_C_ne_zero z he
    simp only [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain]
    rw [roots_mul (mul_ne_zero (by simpa using X_sub_C_ne_zero a) (by simpa using hprod)),
      reverse_linear_roots _ hA, hS]
    rfl

/-- Reversal sends every root to its reciprocal, including its multiplicity. -/
theorem reverse_roots_reciprocal (p : ℂ[X]) (h : p.coeff 0 ≠ 0) :
    p.reverse.roots = p.roots.map Inv.inv := by
  have hp : p ≠ 0 := by
    intro hzero
    simp [hzero] at h
  have hs : ∀ a ∈ p.roots, a ≠ 0 := by
    intro a ha haz
    subst a
    exact h (by simpa [IsRoot, coeff_zero_eq_eval_zero] using (mem_roots hp).mp ha)
  have split : p.Splits := IsAlgClosed.splits p
  calc
    p.reverse.roots = ((C p.leadingCoeff * (p.roots.map fun a => X - C a).prod).reverse).roots :=
      congrArg (fun p : ℂ[X] => p.reverse.roots) split.eq_prod_roots
    _ = p.roots.map Inv.inv := by
      rw [reverse_mul_of_domain, reverse_C, roots_C_mul _ (leadingCoeff_ne_zero.mpr hp)]
      exact reverse_split_roots p.roots hs

noncomputable def strictRootCount (p : ℂ[X]) : ℕ :=
  (p.roots.filter (fun z => z ∈ Metric.ball 0 1)).card

noncomputable def closedRootCount (p : ℂ[X]) : ℕ :=
  (p.roots.filter (fun z => z ∈ Metric.closedBall 0 1)).card

theorem strict_add_closed_reverse (p : ℂ[X]) (h : p.coeff 0 ≠ 0) :
    strictRootCount p + closedRootCount p.reverse = p.natDegree := by
  unfold strictRootCount closedRootCount
  rw [reverse_roots_reciprocal p h, Multiset.filter_map, Multiset.card_map]
  have hp : p ≠ 0 := by
    intro hp
    simp [hp] at h
  have hf : (p.roots.filter (fun z : ℂ => z⁻¹ ∈ Metric.closedBall 0 1)) =
      p.roots.filter (fun z : ℂ => z ∉ Metric.ball 0 1) := by
    apply Multiset.filter_congr
    intro z hz
    have hz0 : z ≠ 0 := by
      intro he
      subst z
      exact h (by simpa [IsRoot, coeff_zero_eq_eval_zero] using (mem_roots hp).mp hz)
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, norm_inv]
    rw [not_lt]
    rw [inv_le_one_iff₀, or_iff_right (not_le.mpr (norm_pos_iff.mpr hz0))]
  simp only [Function.comp_apply]
  rw [hf, ← Multiset.card_add, Multiset.filter_add_not]
  exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm

noncomputable def littlewoodPoly {n : ℕ} (s : Fin (n+1) → Bool) : ℂ[X] :=
  ∑ k : Fin (n+1), monomial k.val (if s k then (1:ℂ) else -1)

private theorem littlewood_coeff {n : ℕ} (s : Fin (n+1) → Bool) (k : Fin (n+1)) :
    (littlewoodPoly s).coeff k.val = (if s k then (1:ℂ) else -1) := by
  rw [littlewoodPoly, finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    have hval : i.val ≠ k.val := fun h => hi (Fin.ext h)
    simp [coeff_monomial, hval]
  · simp

private theorem littlewood_coeff_above {n : ℕ} (s : Fin (n+1) → Bool) {k : ℕ} (h : n < k) :
    (littlewoodPoly s).coeff k = 0 := by
  rw [littlewoodPoly, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have hval : i.val ≠ k := by have := i.isLt; omega
  simp [coeff_monomial, hval]

private theorem littlewood_degree {n : ℕ} (s : Fin (n+1) → Bool) :
    (littlewoodPoly s).natDegree = n := by
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun _ h => littlewood_coeff_above s h)
  · apply le_natDegree_of_ne_zero
    change (littlewoodPoly s).coeff (Fin.last n).val ≠ 0
    rw [littlewood_coeff s (Fin.last n)]
    cases s (Fin.last n) <;> simp

private theorem littlewood_coeff_zero {n : ℕ} (s : Fin (n+1) → Bool) :
    (littlewoodPoly s).coeff 0 ≠ 0 := by
  change (littlewoodPoly s).coeff (0 : Fin (n+1)).val ≠ 0
  rw [littlewood_coeff s 0]
  cases s 0 <;> simp

private def reversedSigns {n : ℕ} (s : Fin (n+1) → Bool) : Fin (n+1) → Bool :=
  fun i => s i.rev

private theorem reversedSigns_involutive {n : ℕ} :
    Function.Involutive (reversedSigns : (Fin (n+1) → Bool) → Fin (n+1) → Bool) := by
  intro s
  funext i
  simp [reversedSigns]

private theorem littlewood_reverse {n : ℕ} (s : Fin (n+1) → Bool) :
    (littlewoodPoly s).reverse = littlewoodPoly (reversedSigns s) := by
  ext k
  by_cases hk : k ≤ n
  · let i : Fin (n+1) := ⟨k, by omega⟩
    have hr : i.rev.val = n-k := by simp [Fin.val_rev, i]
    rw [coeff_reverse, littlewood_degree, revAt_le hk, ← hr]
    change (littlewoodPoly s).coeff i.rev.val = (littlewoodPoly (reversedSigns s)).coeff i.val
    rw [littlewood_coeff, littlewood_coeff]
    rfl
  · rw [coeff_eq_zero_of_natDegree_lt
      (by have := reverse_natDegree_le (littlewoodPoly s); rw [littlewood_degree] at this; omega),
      littlewood_coeff_above _ (by omega)]

noncomputable def littlewoodTail (rootCount : ℂ[X] → ℕ) (η : ℝ) (n : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin (n+1) → Bool)).filter
      (fun s => η ≤ |(rootCount (littlewoodPoly s) : ℝ) / n - 1/2|)).card : ℝ) / 2^(n+1)

/-- Open- and closed-disk deviations have equal probability at every positive degree. -/
theorem littlewood_open_closed_tail {n : ℕ} (hn : 0 < n) (η : ℝ) :
    littlewoodTail strictRootCount η n = littlewoodTail closedRootCount η n := by
  have he (s : Fin (n+1) → Bool) :
      |(strictRootCount (littlewoodPoly s) : ℝ) / n - 1/2| =
      |(closedRootCount (littlewoodPoly (reversedSigns s)) : ℝ) / n - 1/2| := by
    have h := strict_add_closed_reverse _ (littlewood_coeff_zero s)
    rw [littlewood_degree, littlewood_reverse] at h
    have h' : (strictRootCount (littlewoodPoly s) : ℝ) +
        (closedRootCount (littlewoodPoly (reversedSigns s)) : ℝ) = (n:ℝ) := by exact_mod_cast h
    have hh : (strictRootCount (littlewoodPoly s) : ℝ) / n - 1/2 =
        -((closedRootCount (littlewoodPoly (reversedSigns s)) : ℝ) / n - 1/2) := by
      field_simp
      linarith
    rw [hh, abs_neg]
  unfold littlewoodTail
  congr 2
  apply Finset.card_bij (fun s _ => reversedSigns s)
  · intro s hs
    have hs' := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he s) ▸ hs'⟩
  · intro s _ t _ e
    exact reversedSigns_involutive.injective e
  · intro s hs
    refine ⟨reversedSigns s, ?_, reversedSigns_involutive s⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [he (reversedSigns s), reversedSigns_involutive s]
    exact (Finset.mem_filter.mp hs).2
