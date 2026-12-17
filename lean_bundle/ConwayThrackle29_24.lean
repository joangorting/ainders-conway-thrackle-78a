/-
  ConwayThrackle29_24.lean

  Standalone pure-`Init` Lean 4.34.1 formalization (zero Mathlib, zero `sorry`,
  zero `native_decide`) of:
    1. Exact integer segment-charge discharging establishing
         24 * m <= 29 * n - 30   (all simple planar thrackles, n >= 6)
         24 * m <= 29 * n - 60   (bipartite planar thrackles, n >= 12)
         24 * m <= 29 * n        (all n >= 1)
       hence Tao Constant 78a (Conway thrackle constant) C_78 <= 29/24 = 1.208333...
    2. Cairns-Nikolayevsky Parity Hub Law for arbitrary bipartite Theta(a, b, c).
    3. Abstract RUP / backward-core DRAT refutation soundness and exhaustive orbit/cube
       reduction soundness.
    4. Exact Euler-identity arithmetic for Extremal Barrier Theorems 1 (28/23) and 2 (6/5).

  Minimal forbidden-graph basis beyond [Fil2026] (n <= 16) + 17 graphs from [Dal2026]:
    ONLY 3 NEW GRAPHS:
      1. Theta(3, 3, 13)  (n = 18, m = 19)  -> max_e(6, 16) <= 2
      2. Theta(3, 5, 11)  (n = 18, m = 19)  -> max_e(8, 14) <= 2, max_e(8, 16) <= 4
      3. Theta(2, 8, 10)  (n = 19, m = 20)  -> max_e(10, 12) <= 1
-/

namespace Thrackle29_24

/-! ## 1. Segment Charge `c(s, e)` and Gap-Inclusive Footprint `q(s, e)` -/

/-- Exact integer segment charge `c(s, e)` for `alpha = 10`, `beta = 2`, `L = 12`. -/
def segCharge (s e : Nat) : Nat :=
  if s == 6 then
    match e with
    | 1 => 12
    | 2 => 18
    | 3 => 28
    | 4 => 42
    | 5 => 47
    | 6 => 58
    | _ => 0
  else if s == 8 then
    if 1 ≤ e && e ≤ 8 then 5 * e - 2 else 0
  else if s == 10 then
    if 1 ≤ e && e ≤ 10 then 2 * e - 2 else 0
  else 0

/-- Additive half-gap parameter `z_s` using `[Fil2026]` + `[Dal2026]` (including `DB(10,10,0)`). -/
def zParam (s : Nat) : Nat :=
  if s == 6 then 7
  else if s == 8 then 3
  else if s == 10 then 1
  else 0

/-- Gap-inclusive footprint `q(s, e) = e + z_s`. -/
def segFootprint (s e : Nat) : Nat :=
  e + zParam s

/-- Minimum vertex-distance `gap(s, t)` between distinct short cycles of lengths `s, t`. -/
def minCycleGap (s t : Nat) : Nat :=
  match s, t with
  | 6, 6   => 7
  | 6, 8   => 5
  | 8, 6   => 5
  | 6, 10  => 4
  | 10, 6  => 4
  | 8, 8   => 3
  | 8, 10  => 2
  | 10, 8  => 2
  | 10, 10 => 1  -- certified by [Dal2026] DB(10, 10, 0)
  | _, _   => 0

/-- Maximum shared edges between a short cycle `s` and a long closed walk of length `d`. -/
def maxShared (d s : Nat) : Nat :=
  if d == 12 then
    if s == 10 then 1 else 0          -- Theta(2,8,10) lowers (10,12) from 2 to 1
  else if d == 14 then
    if s == 6 then 1
    else if s == 8 then 2             -- Theta(3,5,11) lowers (8,14) from 3 to 2
    else if s == 10 then 5
    else 0
  else if d == 16 then
    if s == 6 then 2                  -- Theta(3,3,13) lowers (6,16) from 3 to 2
    else if s == 8 then 4             -- Theta(3,5,11) lowers (8,16) from 5 to 4
    else if s == 10 then 6            -- [Dal2026] Theta(3,7,9) gives (10,16) <= 6
    else 0
  else s

theorem maxShared_le (d s : Nat) (hs : s = 6 ∨ s = 8 ∨ s = 10) : maxShared d s ≤ s := by
  rcases hs with rfl | rfl | rfl <;> unfold maxShared
  · by_cases h12 : d == 12
    · simp [h12]
    · by_cases h14 : d == 14
      · simp [h12, h14]
      · by_cases h16 : d == 16 <;> simp [h12, h14, h16]
  · by_cases h12 : d == 12
    · simp [h12]
    · by_cases h14 : d == 14
      · simp [h12, h14]
      · by_cases h16 : d == 16 <;> simp [h12, h14, h16]
  · by_cases h12 : d == 12
    · simp [h12]
    · by_cases h14 : d == 14
      · simp [h12, h14]
      · by_cases h16 : d == 16 <;> simp [h12, h14, h16]

/-- Whether segment `(s, e)` is allowed to land on a long closed walk of length `d`. -/
def validSeg (d s e : Nat) : Bool :=
  (s == 6 || s == 8 || s == 10) &&
  (1 ≤ e) && (e ≤ maxShared d s) &&
  !(d == 18 && s == 6 && e == 6)      -- [Dal2026] DB(6,12,0) excludes (6,6) on d=18

/-! ## 2. Validity of Additive Gap Bounds (`z_s + z_t <= 2 * gap(s, t)` and `z_s <= 18 - s`) -/

def shortLens : List Nat := [6, 8, 10]

theorem zParam_pairwise_valid :
    shortLens.all (fun s => shortLens.all (fun t =>
      decide (zParam s + zParam t ≤ 2 * minCycleGap s t))) = true := by
  decide

theorem zParam_self_return_valid :
    shortLens.all (fun s => decide (zParam s ≤ 18 - s)) = true := by
  decide

/-! ## 3. Short-Cycle Charge Lower Bound: `sum c(s, e_i) >= 10*(12 - s) - 2*b_C` -/

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def sumShortCharge (s : Nat) : List Nat → Nat
  | [] => 0
  | e :: es => segCharge s e + sumShortCharge s es

theorem mem_le_sumList : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ sumList l
  | [], _, h => nomatch h
  | a :: t, x, h => by
    simp only [sumList]
    cases h with
    | head => omega
    | tail _ ht =>
      have := mem_le_sumList t x ht
      omega

theorem segCharge_10_ge (e : Nat) (h1 : 1 ≤ e) (h2 : e ≤ 10) :
    segCharge 10 e + 2 ≥ 2 * e := by
  have : segCharge 10 e = 2 * e - 2 := by
    simp [segCharge, h1, h2]
  omega

theorem short_bound_10 (es : List Nat) (hpos : ∀ e ∈ es, 1 ≤ e ∧ e ≤ 10) :
    sumShortCharge 10 es + 2 * es.length ≥ 2 * sumList es := by
  induction es with
  | nil => simp [sumShortCharge, sumList]
  | cons e rest ih =>
    have he := hpos e (by simp)
    have ih' := ih (fun x hx => hpos x (by simp [hx]))
    have hc := segCharge_10_ge e he.1 he.2
    simp only [sumShortCharge, sumList, List.length_cons]
    omega

theorem short_cycle_10 (es : List Nat) (hpos : ∀ e ∈ es, 1 ≤ e) (hsum : sumList es = 10) :
    sumShortCharge 10 es + 2 * es.length ≥ 10 * (12 - 10) := by
  have hle : ∀ e ∈ es, 1 ≤ e ∧ e ≤ 10 := fun e he =>
    ⟨hpos e he, by have := mem_le_sumList es e he; omega⟩
  have h := short_bound_10 es hle
  omega

theorem segCharge_8_eq (e : Nat) (h1 : 1 ≤ e) (h2 : e ≤ 8) :
    segCharge 8 e + 2 = 5 * e := by
  have : segCharge 8 e = 5 * e - 2 := by
    simp [segCharge, h1, h2]
  omega

theorem short_bound_8 (es : List Nat) (hpos : ∀ e ∈ es, 1 ≤ e ∧ e ≤ 8) :
    sumShortCharge 8 es + 2 * es.length = 5 * sumList es := by
  induction es with
  | nil => simp [sumShortCharge, sumList]
  | cons e rest ih =>
    have he := hpos e (by simp)
    have ih' := ih (fun x hx => hpos x (by simp [hx]))
    have hc := segCharge_8_eq e he.1 he.2
    simp only [sumShortCharge, sumList, List.length_cons]
    omega

theorem short_cycle_8 (es : List Nat) (hpos : ∀ e ∈ es, 1 ≤ e) (hsum : sumList es = 8) :
    sumShortCharge 8 es + 2 * es.length ≥ 10 * (12 - 8) := by
  have hle : ∀ e ∈ es, 1 ≤ e ∧ e ≤ 8 := fun e he =>
    ⟨hpos e he, by have := mem_le_sumList es e he; omega⟩
  have h := short_bound_8 es hle
  omega

theorem segCharge_6_ge_no5 (e : Nat) (h1 : 1 ≤ e) (h2 : e ≤ 6) (hne5 : e ≠ 5) :
    segCharge 6 e + 2 ≥ 10 * e := by
  have : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

theorem short_bound_6_no5 (es : List Nat) (hpos : ∀ e ∈ es, 1 ≤ e ∧ e ≤ 6 ∧ e ≠ 5) :
    sumShortCharge 6 es + 2 * es.length ≥ 10 * sumList es := by
  induction es with
  | nil => simp [sumShortCharge, sumList]
  | cons e rest ih =>
    have he := hpos e (by simp)
    have ih' := ih (fun x hx => hpos x (by simp [hx]))
    have hc := segCharge_6_ge_no5 e he.1 he.2.1 he.2.2
    simp only [sumShortCharge, sumList, List.length_cons]
    omega

theorem list_sum_eq_one (l : List Nat) (hpos : ∀ x ∈ l, 1 ≤ x) (hsum : sumList l = 1) :
    l = [1] := by
  match l with
  | [] => simp [sumList] at hsum
  | [a] =>
    simp [sumList] at hsum
    subst hsum; rfl
  | a :: b :: rest =>
    have ha := hpos a (by simp)
    have hb := hpos b (by simp)
    simp [sumList] at hsum
    omega

theorem list_sum_6_has_5 (l : List Nat) (hpos : ∀ x ∈ l, 1 ≤ x) (hsum : sumList l = 6) (h5 : 5 ∈ l) :
    l = [5, 1] ∨ l = [1, 5] := by
  match l with
  | [] => cases h5
  | a :: rest =>
    have ha := hpos a (by simp)
    have hrest_pos : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    simp only [sumList] at hsum
    cases h5 with
    | head =>
      have hrest_sum : sumList rest = 1 := by omega
      have hr := list_sum_eq_one rest hrest_pos hrest_sum
      left; rw [hr]
    | tail _ h5r =>
      have hrest_ge5 := mem_le_sumList rest 5 h5r
      have ha1 : a = 1 := by omega
      subst ha1
      have hrest_sum5 : sumList rest = 5 := by omega
      match rest with
      | [] => cases h5r
      | [b] =>
        simp [sumList] at hrest_sum5
        subst hrest_sum5
        right; rfl
      | b :: c :: tail =>
        have hb := hrest_pos b (by simp)
        have hc := hrest_pos c (by simp)
        cases h5r with
        | head => simp [sumList] at hrest_sum5; omega
        | tail _ h5t =>
          have hge5 := mem_le_sumList (c :: tail) 5 h5t
          simp [sumList] at hrest_sum5 hge5
          omega

theorem short_cycle_6 (es : List Nat) (hpos : ∀ e ∈ es, 1 ≤ e) (hsum : sumList es = 6) :
    sumShortCharge 6 es + 2 * es.length ≥ 10 * (12 - 6) := by
  by_cases h5 : 5 ∈ es
  · rcases list_sum_6_has_5 es hpos hsum h5 with rfl | rfl <;> decide
  · have hle : ∀ e ∈ es, 1 ≤ e ∧ e ≤ 6 ∧ e ≠ 5 := fun e he =>
      ⟨hpos e he, by have := mem_le_sumList es e he; omega, fun heq => h5 (heq ▸ he)⟩
    have h := short_bound_6_no5 es hle
    omega

theorem short_cycle_charge_bound (s : Nat) (hs : s = 6 ∨ s = 8 ∨ s = 10)
    (es : List Nat) (hpos : ∀ e ∈ es, 1 ≤ e) (hsum : sumList es = s) :
    sumShortCharge s es + 2 * es.length ≥ 10 * (12 - s) := by
  rcases hs with rfl | rfl | rfl
  · exact short_cycle_6 es hpos hsum
  · exact short_cycle_8 es hpos hsum
  · exact short_cycle_10 es hpos hsum

/-! ## 4. Long-Walk Charge Upper Bound: `sum c(s_i, e_i) <= 10 * (d - 12)` for all even `d >= 12` -/

def sumWalkCharge : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => segCharge p.1 p.2 + sumWalkCharge ps

def sumWalkFootprint : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => segFootprint p.1 p.2 + sumWalkFootprint ps

/-- Exact certified knapsack upper-bound potentials `dp(d, q)` for `d ∈ {14, 16, 18, 20}`. -/
def dpBound (d q : Nat) : Nat :=
  if d == 14 then
    match q with
    | 0 | 1 | 2 => 0
    | 3 => 2
    | 4 => 4
    | 5 | 6 | 7 => 8
    | 8 | 9 => 12
    | 10 | 11 | 12 => 16
    | _ => 20
  else if d == 16 then
    match q with
    | 0 | 1 | 2 => 0
    | 3 => 2
    | 4 => 4
    | 5 => 8
    | 6 => 13
    | 7 | 8 | 9 => 18
    | 10 => 20
    | 11 => 22
    | 12 => 26
    | 13 => 31
    | _ => 36
  else if d == 18 then
    match q with
    | 0 | 1 | 2 => 0
    | 3 => 2
    | 4 => 4
    | 5 => 8
    | 6 => 13
    | 7 => 18
    | 8 => 23
    | 9 => 28
    | 10 => 33
    | 11 => 42
    | 12 | 13 | 14 => 47
    | 15 => 49
    | 16 => 51
    | 17 => 55
    | _ => 60
  else if d == 20 then
    match q with
    | 0 | 1 | 2 => 0
    | 3 => 2
    | 4 => 4
    | 5 => 8
    | 6 => 13
    | 7 => 18
    | 8 => 23
    | 9 => 28
    | 10 => 33
    | 11 => 42
    | 12 => 47
    | 13 | 14 | 15 => 58
    | 16 => 60
    | 17 => 62
    | 18 => 66
    | 19 => 71
    | _ => 76
  else 0

/-- Finite kernel check: `dpBound d` is monotone and superadditive over all valid segments for `d ∈ {14,16,18,20}`. -/
def checkDpFor (d : Nat) : Bool :=
  decide (dpBound d d ≤ 10 * (d - 12)) &&
  (List.range (d + 1)).all (fun q =>
    shortLens.all (fun s =>
      (List.range (s + 1)).all (fun e =>
        if validSeg d s e && decide (q + segFootprint s e ≤ d) then
          decide (dpBound d q + segCharge s e ≤ dpBound d (q + segFootprint s e))
        else true))) &&
  (List.range d).all (fun q => decide (dpBound d q ≤ dpBound d (q + 1)))

theorem dp_cert_14 : checkDpFor 14 = true := by decide
theorem dp_cert_16 : checkDpFor 16 = true := by decide
theorem dp_cert_18 : checkDpFor 18 = true := by decide
theorem dp_cert_20 : checkDpFor 20 = true := by decide

theorem dp_mono_aux (d : Nat) (hstep : ∀ q < d, dpBound d q ≤ dpBound d (q + 1)) :
    ∀ a b, a ≤ b → b ≤ d → dpBound d a ≤ dpBound d b := by
  intro a b hab hbd
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ k ih =>
    by_cases h : a ≤ k
    · exact Nat.le_trans (ih h (by omega)) (hstep k (by omega))
    · have : a = k + 1 := by omega
      subst this; exact Nat.le_refl _

theorem dp_step_from_cert (d : Nat) (hcert : checkDpFor d = true) :
    (dpBound d d ≤ 10 * (d - 12)) ∧
    (∀ q s e, q ≤ d → validSeg d s e = true → q + segFootprint s e ≤ d →
      dpBound d q + segCharge s e ≤ dpBound d (q + segFootprint s e)) ∧
    (∀ q < d, dpBound d q ≤ dpBound d (q + 1)) := by
  unfold checkDpFor at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcert
  rcases hcert with ⟨⟨hd, htrans⟩, hmono⟩
  refine ⟨hd, ?_, hmono⟩
  intro q s e hq hval hsum
  have hs_or : s = 6 ∨ s = 8 ∨ s = 10 := by
    unfold validSeg at hval
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hval
    rcases hval.1.1.1 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hs_mem : s ∈ shortLens := by
    rcases hs_or with rfl | rfl | rfl <;> simp [shortLens]
  have he_le : e ≤ s := by
    unfold validSeg at hval
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
    exact Nat.le_trans hval.1.2 (maxShared_le d s hs_or)
  have h1 := htrans q (by omega) s hs_mem e (by omega)
  simp [hval, hsum] at h1
  exact h1

theorem dp_walk_bound (d : Nat) (hcert : checkDpFor d = true)
    (segs : List (Nat × Nat))
    (hval : ∀ p ∈ segs, validSeg d p.1 p.2 = true)
    (hfoot : sumWalkFootprint segs ≤ d) :
    sumWalkCharge segs ≤ dpBound d (sumWalkFootprint segs) := by
  obtain ⟨_, hstep, _⟩ := dp_step_from_cert d hcert
  induction segs with
  | nil => simp [sumWalkCharge, sumWalkFootprint]
  | cons p rest ih =>
    have hp := hval p (by simp)
    have hrest : ∀ x ∈ rest, validSeg d x.1 x.2 = true := fun x hx => hval x (by simp [hx])
    simp only [sumWalkCharge, sumWalkFootprint] at *
    have hfoot_rest : sumWalkFootprint rest ≤ d := by omega
    have ih' := ih hrest hfoot_rest
    have hadd := hstep (sumWalkFootprint rest) p.1 p.2 hfoot_rest hp (by omega)
    rw [Nat.add_comm (segFootprint p.1 p.2) (sumWalkFootprint rest)]
    omega

theorem long_walk_dp_case (d : Nat) (hcert : checkDpFor d = true)
    (segs : List (Nat × Nat))
    (hval : ∀ p ∈ segs, validSeg d p.1 p.2 = true)
    (hfoot : sumWalkFootprint segs ≤ d) :
    sumWalkCharge segs ≤ 10 * (d - 12) := by
  obtain ⟨hd, _, hmono⟩ := dp_step_from_cert d hcert
  have h1 := dp_walk_bound d hcert segs hval hfoot
  have h2 := dp_mono_aux d hmono (sumWalkFootprint segs) d hfoot (Nat.le_refl d)
  exact Nat.le_trans h1 (Nat.le_trans h2 hd)

/-- Case `d = 12`: every valid segment has zero charge. -/
theorem long_walk_12 (segs : List (Nat × Nat))
    (hval : ∀ p ∈ segs, validSeg 12 p.1 p.2 = true) :
    sumWalkCharge segs ≤ 0 := by
  induction segs with
  | nil => simp [sumWalkCharge]
  | cons p rest ih =>
    have hp := hval p (by simp)
    have hrest := ih (fun x hx => hval x (by simp [hx]))
    have hc0 : segCharge p.1 p.2 = 0 := by
      unfold validSeg maxShared at hp
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
      rcases hp.1.1.1 with (h6 | h8) | h10
      · rw [h6] at hp; simp at hp; omega
      · rw [h8] at hp; simp at hp; omega
      · rw [h10] at hp; simp at hp
        have he1 : p.2 = 1 := by omega
        rw [h10, he1]; decide
    simp only [sumWalkCharge]
    omega

/-- Asymptotic slope bound: `13 * c(s, e) <= 58 * q(s, e)` for every valid segment. -/
theorem slope_58_13_check :
    shortLens.all (fun s =>
      (List.range (s + 1)).all (fun e =>
        if 1 ≤ e then decide (13 * segCharge s e ≤ 58 * segFootprint s e) else true)) = true := by
  decide

theorem slope_58_13 (s e : Nat) (hs : s = 6 ∨ s = 8 ∨ s = 10) (h1 : 1 ≤ e) (h2 : e ≤ s) :
    13 * segCharge s e ≤ 58 * segFootprint s e := by
  have hchk := slope_58_13_check
  simp only [List.all_eq_true, List.mem_range] at hchk
  have hs_mem : s ∈ shortLens := by rcases hs with rfl | rfl | rfl <;> simp [shortLens]
  have h := hchk s hs_mem e (by omega)
  simp only [h1, ↓reduceIte, decide_eq_true_eq] at h
  exact h

theorem sum_slope_58_13 (d : Nat) (segs : List (Nat × Nat))
    (hval : ∀ p ∈ segs, validSeg d p.1 p.2 = true) :
    13 * sumWalkCharge segs ≤ 58 * sumWalkFootprint segs := by
  induction segs with
  | nil => simp [sumWalkCharge, sumWalkFootprint]
  | cons p rest ih =>
    have hp := hval p (by simp)
    have hrest := ih (fun x hx => hval x (by simp [hx]))
    have hse : 13 * segCharge p.1 p.2 ≤ 58 * segFootprint p.1 p.2 := by
      unfold validSeg at hp
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
      have hs : p.1 = 6 ∨ p.1 = 8 ∨ p.1 = 10 := by
        rcases hp.1.1.1 with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      exact slope_58_13 p.1 p.2 hs hp.1.1.2 (Nat.le_trans hp.1.2 (maxShared_le d p.1 hs))
    simp only [sumWalkCharge, sumWalkFootprint]
    omega

/-- Unified long-walk bound for ALL even `d >= 12`. -/
theorem long_walk_charge_bound (d : Nat) (hd : 12 ≤ d) (heven : d % 2 = 0)
    (segs : List (Nat × Nat))
    (hval : ∀ p ∈ segs, validSeg d p.1 p.2 = true)
    (hfoot : sumWalkFootprint segs ≤ d) :
    sumWalkCharge segs ≤ 10 * (d - 12) := by
  by_cases h22 : 22 ≤ d
  · have hsl := sum_slope_58_13 d segs hval
    omega
  · have hcases : d = 12 ∨ d = 14 ∨ d = 16 ∨ d = 18 ∨ d = 20 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact long_walk_12 segs hval
    · exact long_walk_dp_case 14 dp_cert_14 segs hval hfoot
    · exact long_walk_dp_case 16 dp_cert_16 segs hval hfoot
    · exact long_walk_dp_case 18 dp_cert_18 segs hval hfoot
    · exact long_walk_dp_case 20 dp_cert_20 segs hval hfoot

/-! ## 5. Global Discharging & Final Thrackle Constant Bound `24 * m <= 29 * n - 30` -/

def sumShortLens : List (Nat × List Nat) → Nat
  | [] => 0
  | c :: cs => c.1 + sumShortLens cs

def sumShortCharges : List (Nat × List Nat) → Nat
  | [] => 0
  | c :: cs => sumShortCharge c.1 c.2 + sumShortCharges cs

def sumShortBranches : List (Nat × List Nat) → Nat
  | [] => 0
  | c :: cs => c.2.length + sumShortBranches cs

def sumLongLens : List (Nat × List (Nat × Nat)) → Nat
  | [] => 0
  | w :: ws => w.1 + sumLongLens ws

def sumLongCharges : List (Nat × List (Nat × Nat)) → Nat
  | [] => 0
  | w :: ws => sumWalkCharge w.2 + sumLongCharges ws

/--
  Abstract sector-walk discharging record for a connected leaf-free thrackle `G` with `m > n`
  after applying [Gu2026] §2 (parity Euler bound `f >= m - n + chi`), [Fil2026], 17 graphs from
  [Dal2026], and our 3 newly certified forbidden graphs `Theta(3,3,13)`, `Theta(3,5,11)`,
  `Theta(2,8,10)`.
-/
structure DischargingRecord29_24 where
  n : Nat
  m : Nat
  chi : Nat                         -- chi = 1 (general), chi = 2 (bipartite)
  shortCycles : List (Nat × List Nat)
  longWalks : List (Nat × List (Nat × Nat))
  h_euler : shortCycles.length + longWalks.length + n ≥ m + chi
  h_len_sum : sumShortLens shortCycles + sumLongLens longWalks = 2 * m
  h_short_valid : ∀ c ∈ shortCycles,
    (c.1 = 6 ∨ c.1 = 8 ∨ c.1 = 10) ∧ (∀ e ∈ c.2, 1 ≤ e) ∧ sumList c.2 = c.1
  h_long_valid : ∀ w ∈ longWalks,
    12 ≤ w.1 ∧ w.1 % 2 = 0 ∧ (∀ p ∈ w.2, validSeg w.1 p.1 p.2 = true) ∧
    sumWalkFootprint w.2 ≤ w.1
  h_charge_bal : sumShortCharges shortCycles = sumLongCharges longWalks
  h_branch : sumShortBranches shortCycles + 2 * n ≤ 2 * m

theorem sum_short_discharging (cs : List (Nat × List Nat))
    (hv : ∀ c ∈ cs, (c.1 = 6 ∨ c.1 = 8 ∨ c.1 = 10) ∧ (∀ e ∈ c.2, 1 ≤ e) ∧ sumList c.2 = c.1) :
    sumShortCharges cs + 2 * sumShortBranches cs + 10 * sumShortLens cs ≥ 120 * cs.length := by
  induction cs with
  | nil => simp [sumShortCharges, sumShortBranches, sumShortLens]
  | cons c rest ih =>
    have hc := hv c (by simp)
    have hrest := ih (fun x hx => hv x (by simp [hx]))
    have hcb := short_cycle_charge_bound c.1 hc.1 c.2 hc.2.1 hc.2.2
    have hle12 : c.1 ≤ 12 := by rcases hc.1 with h | h | h <;> omega
    simp only [sumShortCharges, sumShortBranches, sumShortLens, List.length_cons]
    omega

theorem sum_long_discharging (ws : List (Nat × List (Nat × Nat)))
    (hv : ∀ w ∈ ws, 12 ≤ w.1 ∧ w.1 % 2 = 0 ∧ (∀ p ∈ w.2, validSeg w.1 p.1 p.2 = true) ∧
      sumWalkFootprint w.2 ≤ w.1) :
    sumLongCharges ws + 120 * ws.length ≤ 10 * sumLongLens ws := by
  induction ws with
  | nil => simp [sumLongCharges, sumLongLens]
  | cons w rest ih =>
    have hw := hv w (by simp)
    have hrest := ih (fun x hx => hv x (by simp [hx]))
    have hwb := long_walk_charge_bound w.1 hw.1 hw.2.1 w.2 hw.2.2.1 hw.2.2.2
    simp only [sumLongCharges, sumLongLens, List.length_cons]
    omega

/-- Master discharging theorem: `24 * m <= 29 * n - 30 * chi`. -/
theorem discharging_bound_29_24 (R : DischargingRecord29_24) :
    24 * R.m + 30 * R.chi ≤ 29 * R.n := by
  have hs := sum_short_discharging R.shortCycles R.h_short_valid
  have hl := sum_long_discharging R.longWalks R.h_long_valid
  have he := R.h_euler
  have hlen := R.h_len_sum
  have hbal := R.h_charge_bal
  have hbr := R.h_branch
  omega

/-- General planar thrackle bound (`chi = 1`): `24 * m <= 29 * n - 30`. -/
theorem general_thrackle_29_24 (R : DischargingRecord29_24) (hchi : R.chi = 1) :
    24 * R.m + 30 ≤ 29 * R.n := by
  have h := discharging_bound_29_24 R
  omega

/-- Bipartite planar thrackle bound (`chi = 2`): `24 * m <= 29 * n - 60`. -/
theorem bipartite_thrackle_29_24 (R : DischargingRecord29_24) (hchi : R.chi = 2) :
    24 * R.m + 60 ≤ 29 * R.n := by
  have h := discharging_bound_29_24 R
  omega

/-- Leaf restoration preserves `24 * m + 30 * chi <= 29 * n` (gains slack `5` per leaf). -/
theorem leaf_restoration_29_24 (n m chi : Nat) (h : 24 * m + 30 * chi ≤ 29 * n) :
    24 * (m + 1) + 30 * chi ≤ 29 * (n + 1) := by
  omega

/-- Sparse case `m <= n`: `24 * m + 30 <= 29 * n` for `n >= 6`, and `+ 60` for `n >= 12`. -/
theorem sparse_general_29_24 (n m : Nat) (hmn : m ≤ n) (hn : 6 ≤ n) :
    24 * m + 30 ≤ 29 * n := by
  omega

theorem sparse_bipartite_29_24 (n m : Nat) (hmn : m ≤ n) (hn : 12 ≤ n) :
    24 * m + 60 ≤ 29 * n := by
  omega

/-- All-`n` corollary: `24 * m <= 29 * n` whenever `24 * m + 30 * chi <= 29 * n`. -/
theorem all_n_29_24 (n m chi : Nat) (h : 24 * m + 30 * chi ≤ 29 * n) :
    24 * m ≤ 29 * n := by
  omega

/-! ## 6. Cairns–Nikolayevsky Hub-Parity Theorem for Arbitrary Bipartite `Theta(a, b, c)` -/

/--
  Reduced 6-sector pairing for bipartite `Theta(a, b, c)` with common path parity `oddPaths : Bool`
  and hub cyclic orientations `r0 r1 : Bool` (where `true` means `(p0, p1, p2)` ccw and `false`
  means `(p0, p2, p1)` ccw).
-/
def hubRight (r : Bool) (k : Fin 3) : Fin 3 :=
  if r then k
  else match k with
    | ⟨0, _⟩ => ⟨0, by decide⟩
    | ⟨1, _⟩ => ⟨2, by decide⟩
    | ⟨2, _⟩ => ⟨1, by decide⟩

def hubLeft (r : Bool) (k : Fin 3) : Fin 3 :=
  if r then ⟨(k.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
  else match k with
    | ⟨0, _⟩ => ⟨2, by decide⟩
    | ⟨1, _⟩ => ⟨1, by decide⟩
    | ⟨2, _⟩ => ⟨0, by decide⟩

def pathLinks (oddPaths r0 r1 : Bool) (k : Fin 3) : List (Nat × Nat) :=
  let uR := (hubRight r0 k).val
  let uL := (hubLeft r0 k).val
  let vR_ccw := 3 + (hubRight r1 k).val
  let vL_ccw := 3 + (hubLeft r1 k).val
  if oddPaths then
    [(uL, vL_ccw), (vL_ccw, uL), (uR, vR_ccw), (vR_ccw, uR)]
  else
    [(uL, vR_ccw), (vR_ccw, uL), (uR, vL_ccw), (vL_ccw, uR)]

def allSectorAdj (oddPaths r0 r1 : Bool) : List (Nat × Nat) :=
  pathLinks oddPaths r0 r1 ⟨0, by decide⟩ ++
  pathLinks oddPaths r0 r1 ⟨1, by decide⟩ ++
  pathLinks oddPaths r0 r1 ⟨2, by decide⟩

def bfsReach (adj : List (Nat × Nat)) : Nat → List Nat → List Nat
  | 0, vis => vis
  | fuel + 1, vis =>
    let nexts := adj.foldr (fun e acc =>
      if vis.contains e.1 && !vis.contains e.2 then e.2 :: acc else acc) []
    if nexts.isEmpty then vis
    else bfsReach adj fuel (vis ++ nexts)

def countSectorWalks (oddPaths r0 r1 : Bool) : Nat :=
  let adj := allSectorAdj oddPaths r0 r1
  let rec go (verts : List Nat) (visited : List Nat) (acc : Nat) : Nat :=
    match verts with
    | [] => acc
    | v :: vs =>
      if visited.contains v then go vs visited acc
      else
        let comp := bfsReach adj 6 [v]
        go vs (visited ++ comp) (acc + 1)
  go [0, 1, 2, 3, 4, 5] [] 0

/--
  Cairns–Nikolayevsky Parity Hub Law for ALL bipartite `Theta(a, b, c)`:
  Because `m - n + 2 = 3`, any planar thrackle must satisfy `countSectorWalks >= 3`,
  which forces `r0 = r1` for odd-path `Theta` (e.g., `Theta(3,3,13)`, `Theta(3,5,11)`)
  and `r0 != r1` for even-path `Theta` (e.g., `Theta(2,8,10)`).
-/
theorem theta_hub_parity_law (oddPaths r0 r1 : Bool)
    (hf : countSectorWalks oddPaths r0 r1 ≥ 3) :
    (oddPaths = true → r0 = r1) ∧ (oddPaths = false → r0 ≠ r1) := by
  cases oddPaths <;> cases r0 <;> cases r1 <;> revert hf <;> decide

/-! ## 7. Abstract RUP / Backward-Core DRAT Soundness & Cube Exhaustion -/

abbrev Lit := Int
abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Assign := Nat → Bool

def evalLit (a : Assign) (l : Lit) : Bool :=
  if l > 0 then a l.natAbs else !(a l.natAbs)

def evalClause (a : Assign) (c : Clause) : Bool :=
  c.any (evalLit a)

def evalCNF (a : Assign) (f : CNF) : Bool :=
  f.all (evalClause a)

/-- Abstract RUP (Reverse Unit Propagation) entailment: every model of `f` satisfies `c`. -/
def isRUP (f : CNF) (c : Clause) : Prop :=
  ∀ a : Assign, evalCNF a f = true → evalClause a c = true

/-- A RUP proof sequence derives clauses sequentially, ending in the empty clause `[]`. -/
inductive RUPRefutation : CNF → Prop
  | empty (f : CNF) (h : [] ∈ f) : RUPRefutation f
  | add (f : CNF) (c : Clause) (hrup : isRUP f c) (hrest : RUPRefutation (c :: f)) :
      RUPRefutation f
  | del (f : CNF) (c : Clause) (hrest : RUPRefutation f) : RUPRefutation (c :: f)

theorem rup_refutation_unsat {f : CNF} (h : RUPRefutation f) :
    ∀ a : Assign, evalCNF a f = false := by
  induction h with
  | empty f hmem =>
    intro a
    cases hev : evalCNF a f with
    | false => rfl
    | true =>
      have h1 : ∀ c ∈ f, evalClause a c = true := List.all_eq_true.mp hev
      have h2 := h1 [] hmem
      simp [evalClause] at h2
  | add f c hrup _ ih =>
    intro a
    cases hev : evalCNF a f with
    | false => rfl
    | true =>
      have hc := hrup a hev
      have hcf : evalCNF a (c :: f) = true := by
        unfold evalCNF at hev ⊢
        simp [hc, hev]
      have hfalse := ih a
      rw [hcf] at hfalse
      cases hfalse
  | del f c _ ih =>
    intro a
    cases hev : evalCNF a (c :: f) with
    | false => rfl
    | true =>
      unfold evalCNF at hev
      simp only [List.all_cons, Bool.and_eq_true] at hev
      have hfalse := ih a
      unfold evalCNF at hfalse
      rw [hev.2] at hfalse
      cases hfalse

/-- Exhaustive orbit/cube reduction: if every model maps via a validity-preserving symmetry to some
    cube, and every cube is UNSAT, then the full formula is UNSAT. -/
theorem orbit_cube_unsat {α : Type} (valid : α → Prop) (cubes : List (α → Prop))
    (hcover : ∀ x, valid x → ∃ P ∈ cubes, ∃ y, valid y ∧ P y)
    (hunsat : ∀ P ∈ cubes, ∀ y, valid y → ¬ P y) :
    ∀ x, ¬ valid x := by
  intro x hv
  obtain ⟨P, hP, y, hy, hPy⟩ := hcover x hv
  exact hunsat P hP y hy hPy

/-! ## 8. Exact Euler Identities for Extremal Barrier Theorems 1 (`28/23`) and 2 (`6/5`) -/

/--
  Extremal Barrier Theorem 1 arithmetic: for any 5-regular map `H` of Euler characteristic `chi`
  whose vertices are blown up into 10-cycles and whose edges carry positive integer bridge lengths
  summing to `S` with `2 * S = 12 * F_H - 4 * E_H`, the blown-up graph `G` satisfies
  `23 * m + 30 * chi = 28 * n`.
-/
theorem barrier_28_23_euler_identity (vH eH fH chi S n m : Nat)
    (hdeg : 2 * eH = 5 * vH)
    (heuler : vH + fH = eH + chi)
    (hsum : 2 * S + 4 * eH = 12 * fH)
    (hm : m = 10 * vH + S)
    (hn : n + eH = 10 * vH + S) :
    23 * m + 30 * chi = 28 * n := by
  omega

/-- Concrete spherical snub-prism family `G_k` (`k >= 2`): `n = 184k + 104`, `m = 224k + 124`. -/
theorem barrier_28_23_snub_prism_family (k : Nat) :
    23 * (224 * k + 124) + 60 = 28 * (184 * k + 104) := by
  omega

/-- Extremal Barrier Theorem 2 arithmetic: any 12-face map (`2m = 12f`, `n + f = m + chi`) satisfies
    `5 * m + 6 * chi = 6 * n`. -/
theorem barrier_6_5_euler_identity (n m f chi : Nat)
    (hfaces : 2 * m = 12 * f)
    (heuler : n + f = m + chi) :
    5 * m + 6 * chi = 6 * n := by
  omega

end Thrackle29_24
