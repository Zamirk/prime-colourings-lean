import Bits

/-!
# One explicit partition that works simultaneously for every n ≥ 37

The induction on prime counts and the dyadic estimate adapt the proof of
OEIS A382871 by @my-other-github-account (Hermes), PR 54748. We change
the seeds, prescribe every colour and keep a stronger linear invariant.
See ATTRIBUTION.md for the source and the changes.
Samir Kahvedzic (@Zamirk), assisted by OpenAI Codex. Apache 2.0.
-/

namespace PrimeColours
open Finset

def red : List ℕ := [2,7,11,31,37,41,43,47,53,59,61,67]

def blue : List ℕ := [3,5,13,17,19,23,29,71,73,79,83,89]

/-- Through 89 use the two seed lists. After that, odd prime indices
are red and even prime indices are blue. Indices begin at 1 for 2. -/
def colour (p : ℕ) : Bool :=
  if p ≤ 89 then decide (p ∈ red) else decide (p.primeCounting % 2 = 1)

private def Covers (s : Finset ℕ) (l u : ℕ) :=
  ∀ n, l ≤ n → n ≤ u → Represents s n

private theorem extend {s : Finset ℕ} {l u p : ℕ} (h : Covers s l u) (hp : p ∉ s) (hw : p+l ≤ u+1) : Covers (insert p s) l (u+p) := by
  intro n hn hu
  by_cases hnu : n ≤ u
  · obtain ⟨t, ht, e⟩ := h n hn hnu
    exact ⟨t, ht.trans (Finset.subset_insert _ _), e⟩
  · obtain ⟨t, ht, e⟩ := h (n-p) (by omega) (by omega)
    refine ⟨insert p t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun hh => hp (ht hh)), e]; omega

private theorem countEst (x : ℕ) (hx : 89 ≤ x) : x ≤ (x.log2+1)*(x.primeCounting+1) := by
  have hp := Chebyshev.pi_ge x
  have xpos : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have h := (div_le_iff₀ (Real.log_pos xpos)).mp hp
  have hr : (x:ℝ)+1 ≤ 2^(x.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=x))
  have hL := Real.log_le_log (by positivity : 0 < (x:ℝ)+1) hr
  rw [Real.log_pow] at hL
  have hM := Real.log_le_log (by linarith : 0 < (x:ℝ)) (by linarith : (x:ℝ) ≤ x+1)
  have hh := mul_le_mul_of_nonneg_left (hM.trans hL) (Nat.cast_nonneg (α:=ℝ) x.primeCounting)
  have hh' : (x:ℝ)*Real.log 2 ≤ ((x.log2+1:ℕ):ℝ)*((x.primeCounting+1:ℕ):ℝ)*Real.log 2 := by push_cast at *; nlinarith only [h, hL, hh]
  exact_mod_cast (le_of_mul_le_mul_right hh' (Real.log_pos (by norm_num)))
private theorem dyadic (t : ℕ) (ht : 12 ≤ t) : 20*(t+1)^2 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ 2]; nlinarith [Nat.mul_self_le_mul_self ht]
private theorem sumBound (s : Finset ℕ) (k : ℕ) : k*s.card ≤ (∑ i ∈ s, i)+k*k := by
  let a := s.filter (fun i => i < k)
  let b := s.filter (fun i => ¬ i < k)
  have h1 : a ⊆ Finset.range k := by intro i h; exact Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  have h2 := Finset.card_le_card h1
  simp only [Finset.card_range] at h2
  have h3 : k*b.card ≤ ∑ i ∈ b, i := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (s:=b) (f:=fun _ => k) (g:=id) (fun i hi => Nat.le_of_not_gt (Finset.mem_filter.mp hi).2))
  have h4 : (∑ i ∈ b, i) ≤ ∑ i ∈ s, i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hh : a.card+b.card = s.card := Finset.card_filter_add_card_filter_not _
  nlinarith only [Nat.mul_le_mul_left k h2, h3, h4, congrArg (k* ·) hh]

private def Good (x : ℕ) (c : Bool) (s : Finset ℕ) :=
  (∀ p ∈ s, p ≤ x ∧ p.Prime ∧ colour p = c) ∧
  s.card = (x.primeCounting + (if c then 1 else 0))/2 ∧
  (459 ≤ ∑ i ∈ s, i ∧ 62*s.card ≤ (∑ i ∈ s, i)+285) ∧
  Covers s 37 ((∑ i ∈ s, i)-37)

private theorem width {x : ℕ} (hx : 89 ≤ x) {c : Bool} {s : Finset ℕ} (h : Good x c s) :
    x+142 ≤ ∑ i ∈ s, i := by
  let d := x.log2+1
  have b : x ≤ d*(2*s.card+2) :=
    (countEst x hx).trans (Nat.mul_le_mul_left d (by have := h.2.1; cases c <;> simp at this <;> omega))
  obtain ⟨hl,hw⟩ := h.2.2.1
  by_cases hd : d ≤ 12
  · have := b.trans (Nat.mul_le_mul_right _ hd)
    omega
  have ht : 12 ≤ x.log2 := by dsimp [d] at hd; omega
  have hh : 20*d^2 ≤ x := (dyadic _ ht).trans (Nat.log2_self_le (by omega))
  have ee : 13 ≤ d := by omega
  nlinarith only [b,hh,ee,Nat.mul_self_le_mul_self ee,sumBound s (4*d)]

private theorem base (c : Bool) : ∃ s, Good 89 c s := by
  cases c with
  | false =>
    refine ⟨blue.toFinset, by decide, by decide, by decide, ?_⟩
    have e : (∑ p ∈ blue.toFinset, p) = 504 := by decide
    have hb : sums blue &&& interval 37 431 = interval 37 431 := by decide +kernel
    rw [e]
    intro n hn hu
    exact (bit_iff blue (by decide) n).mp ((covers_iff _ _ _).mp hb n hn (by omega))
  | true =>
    refine ⟨red.toFinset, by decide, by decide, by decide, ?_⟩
    have e : (∑ p ∈ red.toFinset, p) = 459 := by decide
    have hr : sums red &&& interval 37 386 = interval 37 386 := by decide +kernel
    rw [e]
    intro n hn hu
    exact (bit_iff red (by decide) n).mp ((covers_iff _ _ _).mp hr n hn (by omega))

private theorem advance (x : ℕ) (hx : 89 ≤ x) (c : Bool)
    (ih : ∃ s, Good x c s) : ∃ s, Good (x+1) c s := by
  obtain ⟨s,h⟩ := ih
  have hw := width hx h
  obtain ⟨hs,hc,hl,hv⟩ := h
  have hn : x+1 ∉ s := fun hp => by have := (hs _ hp).1; omega
  have lift : ∀ p ∈ s, p ≤ x+1 ∧ p.Prime ∧ colour p = c :=
    fun p hp => ⟨(hs _ hp).1.trans (by omega),(hs _ hp).2⟩
  have he := Nat.primesLE_succ x
  by_cases hp : (x+1).Prime
  · rw [if_pos hp] at he
    have eq := congrArg Finset.card he
    rw [Nat.primesLE_card_eq_primeCounting,card_insert_of_notMem (Nat.notMem_primesLE x),
      Nat.primesLE_card_eq_primeCounting] at eq
    by_cases hcol : colour (x+1) = c
    · have hcov := extend hv hn (show x+1+37 ≤ ((∑ p ∈ s, p)-37)+1 by omega)
      refine ⟨insert (x+1) s, ?_, ?_, ?_, ?_⟩
      · intro p hmem
        rcases mem_insert.mp hmem with rfl|hm
        · exact ⟨le_rfl,hp,hcol⟩
        · exact lift _ hm
      · rw [card_insert_of_notMem hn,eq]
        rw [colour, if_neg (by omega : ¬ x+1 ≤ 89), eq] at hcol
        cases c <;> simp at hcol hc ⊢ <;> omega
      · rw [sum_insert hn,card_insert_of_notMem hn]; constructor <;> omega
      · rw [sum_insert hn]
        convert hcov using 1
        omega
    · refine ⟨s,lift,?_,hl,hv⟩
      rw [colour, if_neg (by omega : ¬ x+1 ≤ 89),eq] at hcol
      cases c <;> simp at hc hcol ⊢ <;> omega
  · rw [if_neg hp] at he
    have eq := congrArg Finset.card he
    simp only [Nat.primesLE_card_eq_primeCounting] at eq
    exact ⟨s,lift,by rw [eq]; exact hc,hl,hv⟩

/-- Each n at least 37 is the sum of distinct primes of the specified
colour. The assignment is the same at every n. -/
theorem all_targets (n : ℕ) (hn : 37 ≤ n) (c : Bool) : Monochrome colour c n := by
  let x := n+89
  have hx : 89 ≤ x := by dsimp [x]; omega
  have inv : ∃ s, Good x c s :=
    Nat.le_induction (base c) (fun u hu => advance u hu c) x hx
  obtain ⟨s,hs⟩ := inv
  have hw := width hx hs
  obtain ⟨u,hu,he⟩ := hs.2.2.2 n hn (by dsimp [x] at hw; omega)
  exact ⟨u,fun p hp => (hs.1 _ (hu hp)).2,he⟩

theorem upper_bound : WorksFrom 37 := ⟨colour,all_targets⟩

end PrimeColours
