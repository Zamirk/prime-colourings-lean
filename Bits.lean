import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Convert

/-!
# Exact subset sums with bit masks

Bit n is set exactly when a subset sums to n. Inserting a new prime
amounts to one shift and one bitwise union.
Samir Kahvedzic (@Zamirk), assisted by OpenAI Codex. Apache 2.0.
-/

namespace PrimeColours
open Finset

def Represents (s : Finset ℕ) (n : ℕ) : Prop :=
  ∃ t ⊆ s, ∑ p ∈ t, p = n

/-- A representation with one fixed colour and no repeated prime. -/
def Monochrome (f : ℕ → Bool) (c : Bool) (n : ℕ) : Prop :=
  ∃ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ f p = c) ∧ ∑ p ∈ t, p = n

/-- A single assignment of colours to the primes works at every target
from N onwards, in each colour separately. -/
def WorksFrom (N : ℕ) : Prop :=
  ∃ f : ℕ → Bool, ∀ n : ℕ, N ≤ n → ∀ c : Bool, Monochrome f c n

def augment (p a : ℕ) := a ||| (a <<< p)

def sums : List ℕ → ℕ
  | [] => 1
  | p :: ps => augment p (sums ps)

theorem represents_insert {s : Finset ℕ} {p n : ℕ} (h : p ∉ s) :
    Represents (insert p s) n ↔ Represents s n ∨ (p ≤ n ∧ Represents s (n-p)) := by
  constructor
  · rintro ⟨t,ht,he⟩
    by_cases hp : p ∈ t
    · have hsub : t.erase p ⊆ s := by
        intro q hq
        have hx := mem_erase.mp hq
        exact (mem_insert.mp (ht hx.2)).resolve_left hx.1
      have e := t.sum_erase_add (fun x => x) hp
      exact Or.inr ⟨by omega,t.erase p,hsub, by omega⟩
    · exact Or.inl ⟨t,fun q hq => (mem_insert.mp (ht hq)).resolve_left
        (fun eq => hp (eq ▸ hq)),he⟩
  · rintro (⟨t,ht,he⟩|⟨hle,t,ht,he⟩)
    · exact ⟨t,ht.trans (subset_insert _ _),he⟩
    · refine ⟨insert p t,insert_subset_insert _ ht,?_⟩
      rw [sum_insert (fun hp => h (ht hp)),he]
      omega

theorem bit_iff (ps : List ℕ) (h : ps.Nodup) (n : ℕ) :
    (sums ps).testBit n = true ↔ Represents ps.toFinset n := by
  induction ps generalizing n with
  | nil =>
    have he : (1:ℕ).testBit n = true ↔ n = 0 := by
      rw [show 1 = 2^1-1 from rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      omega
    rw [sums, he]
    simp [Represents]
    omega
  | cons p ps ih =>
    obtain ⟨hp,hs⟩ := List.nodup_cons.mp h
    rw [sums, augment, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, List.toFinset_cons,
      represents_insert (by simpa using hp : p ∉ ps.toFinset), ih hs, ih hs]

def interval (l w : ℕ) := (2^w-1) <<< l

theorem interval_bit (l w n : ℕ) :
    (interval l w).testBit n = true ↔ l ≤ n ∧ n < l+w := by
  rw [interval, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

theorem covers_iff (a l w : ℕ) :
    a &&& interval l w = interval l w ↔
      ∀ n, l ≤ n → n < l+w → a.testBit n = true := by
  constructor
  · intro h n hl hu
    have e := congrArg (fun z : ℕ => z.testBit n) h
    simpa only [Nat.testBit_and, (interval_bit _ _ _).mpr ⟨hl,hu⟩, Bool.and_true] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_and]
    cases he : (interval l w).testBit n with
    | false => simp
    | true =>
      have hi := (interval_bit _ _ _).mp he
      simp [h n hi.1 hi.2]

end PrimeColours
