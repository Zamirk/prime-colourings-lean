import Construction
import Obstruction

/-!
# The sharp threshold for a common partition into two colours

A single red and blue colouring must represent every n ≥ N as a sum of
distinct red primes and also as a sum of distinct blue primes.
Samir Kahvedzic (@Zamirk), assisted by OpenAI Codex. Apache 2.0.
-/

namespace PrimeColours
open Finset

/-- 37 is the least possible starting point when the two pools of primes
must be fixed before the target value is chosen. -/
theorem optimal : IsLeast {N : ℕ | WorksFrom N} 37 := by
  exact ⟨upper_bound,fun N h => lower_bound N h⟩

theorem iff_threshold (N : ℕ) : WorksFrom N ↔ 37 ≤ N :=
  ⟨lower_bound N,fun h => ⟨colour, fun n hn => all_targets n (h.trans hn)⟩⟩

/-- Forgetting the colours gives the two disjoint prime sums in A382871
throughout this range. The original, more flexible question starts at 28. -/
theorem disjoint_representations (n : ℕ) (hn : 37 ≤ n) :
    ∃ S T : Finset ℕ, Disjoint S T ∧ (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ T, p.Prime) ∧
      ∑ p ∈ S, p = n ∧ ∑ p ∈ T, p = n := by
  obtain ⟨S,hs,es⟩ := all_targets n hn true
  obtain ⟨T,ht,et⟩ := all_targets n hn false
  refine ⟨S,T,disjoint_left.mpr ?_,fun p hp => (hs p hp).1,fun p hp => (ht p hp).1,es,et⟩
  intro p h₁ h₂
  have contra := (hs p h₁).2.symm.trans (ht p h₂).2
  contradiction

end PrimeColours
