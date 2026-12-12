import Bits

/-!
# No fixed partition works from 36

Every target from 36 to 50 can use only the fifteen primes through 47.
Compute all two-colour assignments and certify that each misses a target
in at least one colour. The computation runs inside the Lean kernel.
Samir Kahvedzic (@Zamirk), assisted by OpenAI Codex. Apache 2.0.
-/

namespace PrimeColours
open Finset

def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]

private theorem listed : ∀ p < 51, p.Prime → p ∈ smallPrimes := by decide +kernel

/-- At each step, the prime is put in exactly one of the two groups. -/
def allFail : List ℕ → (ℕ → ℕ → Bool) → Bool
  | [], g => g 1 1
  | p :: ps, g => allFail ps (fun a b => g (augment p a) b && g a (augment p b))

private theorem exhaustive (ps : List ℕ) (g : ℕ → ℕ → Bool) (f : ℕ → Bool)
    (h : allFail ps g = true) :
    g (sums (ps.filter f)) (sums (ps.filter (fun p => !(f p)))) = true := by
  induction ps generalizing g with
  | nil => exact h
  | cons p ps ih =>
    rw [allFail] at h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp (ih _ h)
    cases e : f p with
    | true => simpa [List.filter_cons, e, sums] using hl
    | false => simpa [List.filter_cons, e, sums] using hr

def misses (a b : ℕ) : Bool :=
  ((a &&& b) &&& interval 36 15) != interval 36 15

theorem finite_obstruction : allFail smallPrimes misses = true := by decide +kernel

private theorem captured (f : ℕ → Bool) (n : ℕ) (hn : n < 51)
    (h : Monochrome f true n) : (sums (smallPrimes.filter f)).testBit n = true := by
  obtain ⟨t,ht,he⟩ := h
  have hd : smallPrimes.Nodup := by decide
  apply (bit_iff _ (hd.filter _) _).mpr
  refine ⟨t, ?_, he⟩
  intro p hp
  have le : p ≤ ∑ j ∈ t, j := single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hp
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨listed p (by omega) (ht p hp).1, (ht p hp).2⟩)

/-- The obstruction uses only the fifteen targets 36 through 50. -/
theorem obstruction (f : ℕ → Bool) :
    ∃ n, 36 ≤ n ∧ n ≤ 50 ∧ ∃ c, ¬ Monochrome f c n := by
  by_contra! h
  have eq := exhaustive _ _ f finite_obstruction
  have pass : ((sums (smallPrimes.filter f) &&&
      sums (smallPrimes.filter (fun p => !(f p)))) &&& interval 36 15) = interval 36 15 := by
    apply (covers_iff _ _ _).mpr
    intro n hn hu
    rw [Nat.testBit_and, Bool.and_eq_true]
    refine ⟨captured f n hu (h n hn (by omega) true), captured _ n hu ?_⟩
    obtain ⟨t,ht,he⟩ := h n hn (by omega) false
    exact ⟨t, fun p hp => ⟨(ht p hp).1,by simp [(ht p hp).2]⟩,he⟩
  simp [misses,pass] at eq

theorem lower_bound (N : ℕ) (h : WorksFrom N) : 37 ≤ N := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨n,hl,_,c,hc⟩ := obstruction f
  by_contra! hn
  exact hc (hf n (by omega) c)

end PrimeColours
