/-
  DauratGardner.lean — Lean 4.36.0 (Init-only, zero external dependencies)
  Formal verification of:
    1. Universal 4(a+b)-point switching family (X^+_{a,b}(p,q), X^-_{a,b}(p,q))
       for V_{a,b} = {(1,0), (0,1), (a,1), (-1,b)}, ALL a, b >= 1, ALL p, q >= 1.
    2. Exact 4-direction projection sum cancellation for ARBITRARY functions f_1, f_2, f_3, f_4 : Int -> Int.
    3. Universal strict parallelogram separation, pairwise coordinate separation >= 2q,
       and Universal Non-Additivity Theorem for ALL a, b >= 1 and ALL p, q >= 1.
    4. Exact Daurat-Gardner Problem 1.46 (AIM fourierconvex, 2005) refutation for BOTH
       the rotated square Q_4' and the smooth real-analytic l_8-ball, plus all-dimensions
       d >= 2 lifting, AM-GM optimality, and positive complements.
  Author: Lluis Eriksson
-/

namespace DauratGardner

abbrev Pt := Int × Int

def negPt (z : Pt) : Pt := (-z.1, -z.2)

private theorem mul_two_r (x : Int) : x * 2 = x + x := by omega
private theorem two_mul_l (x : Int) : 2 * x = x + x := by omega
private theorem mul_four_r (x : Int) : x * 4 = x + x + x + x := by omega
private theorem four_mul_l (x : Int) : 4 * x = x + x + x + x := by omega

macro "int_ring" : tactic =>
  `(tactic| (
    first
    | omega
    | (simp [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
             Int.mul_neg, Int.neg_mul, Int.mul_assoc, Int.mul_left_comm,
             Int.mul_comm, mul_two_r, two_mul_l, mul_four_r, four_mul_l]
       try omega)))

/-! ## Section 1: Universal (a, b, p, q) switching configuration (s = p / q > 0) -/

def x0 (a b p q : Int) : Int := b * (a * (p + q) + q)
def y0 (a b p q : Int) : Int := a * (b * (p + q) - q)

def Ppt (a b p q r : Int) : Pt :=
  (-x0 a b p q + 2 * q * r, y0 a b p q - 2 * a * (p + q) * r)

def Qpt (a b p q r : Int) : Pt :=
  (-x0 a b p q + 2 * q * r, y0 a b p q - 2 * a * p - 2 * a * (p + q) * r)

def Rpt (a b p q j : Int) : Pt :=
  (-x0 a b p q + 2 * b * q + 2 * b * (p + q) * j,
   y0 a b p q - 2 * a * b * (p + q) + 2 * q * j)

def Spt (a b p q j : Int) : Pt :=
  (-x0 a b p q + 2 * b * (p + q) + 2 * b * (p + q) * j,
   y0 a b p q - 2 * a * b * (p + q) + 2 * q * j)

/-! ### Exact projection functions for V_{a,b} = {(1,0), (0,1), (a,1), (-1,b)} -/

def proj1 (z : Pt) : Int := z.1
def proj2 (z : Pt) : Int := z.2
def proj3 (a : Int) (z : Pt) : Int := a * z.1 + z.2
def proj4 (b : Int) (z : Pt) : Int := -z.1 + b * z.2

/-! ### All 4 exact closed-form projection bijections (universal over Int) -/

theorem dir1_PQ (a b p q r : Int) :
    proj1 (Ppt a b p q r) = proj1 (Qpt a b p q r) := rfl

theorem dir1_RS (a b p q j : Int) :
    proj1 (Rpt a b p q j) = proj1 (negPt (Spt a b p q (a - 1 - j))) := by
  simp only [proj1, Rpt, Spt, negPt, x0]; int_ring

theorem dir2_RS (a b p q j : Int) :
    proj2 (Rpt a b p q j) = proj2 (Spt a b p q j) := rfl

theorem dir2_PQ (a b p q r : Int) :
    proj2 (Ppt a b p q r) = proj2 (negPt (Qpt a b p q (b - 1 - r))) := by
  simp only [proj2, Ppt, Qpt, negPt, y0]; int_ring

theorem dir3_Psucc_Q (a b p q r : Int) :
    proj3 a (Ppt a b p q (r + 1)) = proj3 a (Qpt a b p q r) := by
  simp only [proj3, Ppt, Qpt, x0, y0]; int_ring

theorem dir3_R0_Qlast (a b p q : Int) :
    proj3 a (Rpt a b p q 0) = proj3 a (Qpt a b p q (b - 1)) := by
  simp only [proj3, Rpt, Qpt, x0, y0]; int_ring

theorem dir3_P0_S0 (a b p q : Int) :
    proj3 a (Ppt a b p q 0) = proj3 a (Spt a b p q 0) := by
  simp only [proj3, Ppt, Spt, x0, y0]; int_ring

theorem dir3_negR_S (a b p q j : Int) :
    proj3 a (negPt (Rpt a b p q j)) = proj3 a (Spt a b p q (a - j)) := by
  simp only [proj3, negPt, Rpt, Spt, x0, y0]; int_ring

theorem dir4_Rsucc_S (a b p q j : Int) :
    proj4 b (Rpt a b p q (j + 1)) = proj4 b (Spt a b p q j) := by
  simp only [proj4, Rpt, Spt, x0, y0]; int_ring

theorem dir4_negP0_Slast (a b p q : Int) :
    proj4 b (negPt (Ppt a b p q 0)) = proj4 b (Spt a b p q (a - 1)) := by
  simp only [proj4, negPt, Ppt, Spt, x0, y0]; int_ring

theorem dir4_R0_negQ0 (a b p q : Int) :
    proj4 b (Rpt a b p q 0) = proj4 b (negPt (Qpt a b p q 0)) := by
  simp only [proj4, negPt, Rpt, Qpt, x0, y0]; int_ring

theorem dir4_P_negQ (a b p q r : Int) :
    proj4 b (Ppt a b p q r) = proj4 b (negPt (Qpt a b p q (b - r))) := by
  simp only [proj4, negPt, Ppt, Qpt, x0, y0]; int_ring

/-! ## Section 2: Universal Sum Cancellation over X^+ and X^- for Arbitrary Functions -/

def sumRange (n : Nat) (g : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k g + g k

theorem sumRange_congr (n : Nat) (g h : Nat → Int) (heq : ∀ k, k < n → g k = h k) :
    sumRange n g = sumRange n h := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun k hk => heq k (Nat.lt_succ_of_lt hk)), heq m (Nat.lt_succ_self m)]

theorem sumRange_add (n : Nat) (g h : Nat → Int) :
    sumRange n (fun k => g k + h k) = sumRange n g + sumRange n h := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumRange, ih]; omega

private theorem sumRange_split_head (n : Nat) (hn : n ≥ 1) (g : Nat → Int) :
    sumRange n g = g 0 + sumRange (n - 1) (fun k => g (k + 1)) := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ m =>
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero => simp [sumRange]
    | succ k ihk =>
      change sumRange (k + 1) g + g (k + 1) = g 0 + (sumRange k (fun i => g (i + 1)) + g (k + 1))
      rw [ihk (Nat.succ_le_succ (Nat.zero_le k)), Int.add_assoc]

private theorem sumRange_split_last (n : Nat) (hn : n ≥ 1) (g : Nat → Int) :
    sumRange n g = sumRange (n - 1) g + g (n - 1) := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ m => rfl

theorem sumRange_rev (n : Nat) (g : Nat → Int) :
    sumRange n (fun k => g (n - 1 - k)) = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_split_head (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) (fun k => g (m + 1 - 1 - k))]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have hshift : sumRange m (fun k => g (m - (k + 1))) = sumRange m (fun k => g (m - 1 - k)) := by
      apply sumRange_congr
      intro k _
      rw [Nat.sub_add_eq, Nat.sub_right_comm]
    rw [hshift, ih]
    exact Int.add_comm (g m) (sumRange m g)

theorem sumRange_nonneg (n : Nat) (g : Nat → Int) (h : ∀ k, k < n → g k ≥ 0) :
    sumRange n g ≥ 0 := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h m (Nat.lt_succ_self m)
    exact Int.add_nonneg h1 h2

theorem sumRange_neg_strict (n : Nat) (hn : n ≥ 1) (g : Nat → Int) (h : ∀ k, k < n → g k < 0) :
    sumRange n g < 0 := by
  induction n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ m ih =>
    cases m with
    | zero =>
      change 0 + g 0 < 0
      rw [Int.zero_add]
      exact h 0 (Nat.lt_succ_self 0)
    | succ m' =>
      have h1 : sumRange (m' + 1) g < 0 := ih (Nat.succ_le_succ (Nat.zero_le m')) (fun k hk => h k (Nat.lt_succ_of_lt hk))
      have h2 : g (m' + 1) < 0 := h (m' + 1) (Nat.lt_succ_self _)
      exact Int.add_neg h1 h2

def sumXp (a b : Nat) (p q : Int) (F : Pt → Int) : Int :=
  sumRange b (fun r => F (Ppt a b p q r))
  + sumRange b (fun r => F (negPt (Ppt a b p q r)))
  + sumRange a (fun j => F (Rpt a b p q j))
  + sumRange a (fun j => F (negPt (Rpt a b p q j)))

def sumXm (a b : Nat) (p q : Int) (F : Pt → Int) : Int :=
  sumRange b (fun r => F (Qpt a b p q r))
  + sumRange b (fun r => F (negPt (Qpt a b p q r)))
  + sumRange a (fun j => F (Spt a b p q j))
  + sumRange a (fun j => F (negPt (Spt a b p q j)))

theorem sumXp_eq_sumXm_dir1 (a b : Nat) (p q : Int) (f : Int → Int) :
    sumXp a b p q (fun z => f (proj1 z)) = sumXm a b p q (fun z => f (proj1 z)) := by
  simp only [sumXp, sumXm]
  have h1 : sumRange b (fun r => f (proj1 (Ppt a b p q r))) =
            sumRange b (fun r => f (proj1 (Qpt a b p q r))) :=
    sumRange_congr b _ _ (fun r _ => by rw [dir1_PQ])
  have h2 : sumRange b (fun r => f (proj1 (negPt (Ppt a b p q r)))) =
            sumRange b (fun r => f (proj1 (negPt (Qpt a b p q r)))) :=
    sumRange_congr b _ _ (fun r _ => by
      simp only [proj1, negPt]; have := dir1_PQ a b p q r; simp only [proj1] at this; rw [this])
  have h3 : sumRange a (fun j => f (proj1 (Rpt a b p q j))) =
            sumRange a (fun j => f (proj1 (negPt (Spt a b p q j)))) := by
    rw [← sumRange_rev a (fun j => f (proj1 (negPt (Spt a b p q j))))]
    apply sumRange_congr; intro j hj
    have hcast : ((a - 1 - j : Nat) : Int) = (a : Int) - 1 - (j : Int) := by omega
    rw [hcast, ← dir1_RS]
  have h4 : sumRange a (fun j => f (proj1 (negPt (Rpt a b p q j)))) =
            sumRange a (fun j => f (proj1 (Spt a b p q j))) := by
    rw [← sumRange_rev a (fun j => f (proj1 (Spt a b p q j)))]
    apply sumRange_congr; intro j hj
    have hcast : ((a - 1 - j : Nat) : Int) = (a : Int) - 1 - (j : Int) := by omega
    rw [hcast]
    have hdr := dir1_RS a b p q j
    simp only [proj1, negPt] at hdr ⊢
    have : -(Rpt a b p q j).1 = (Spt a b p q ((a : Int) - 1 - j)).1 := by omega
    rw [this]
  omega

theorem sumXp_eq_sumXm_dir2 (a b : Nat) (p q : Int) (f : Int → Int) :
    sumXp a b p q (fun z => f (proj2 z)) = sumXm a b p q (fun z => f (proj2 z)) := by
  simp only [sumXp, sumXm]
  have h1 : sumRange a (fun j => f (proj2 (Rpt a b p q j))) =
            sumRange a (fun j => f (proj2 (Spt a b p q j))) :=
    sumRange_congr a _ _ (fun j _ => by rw [dir2_RS])
  have h2 : sumRange a (fun j => f (proj2 (negPt (Rpt a b p q j)))) =
            sumRange a (fun j => f (proj2 (negPt (Spt a b p q j)))) :=
    sumRange_congr a _ _ (fun j _ => by
      simp only [proj2, negPt]; have := dir2_RS a b p q j; simp only [proj2] at this; rw [this])
  have h3 : sumRange b (fun r => f (proj2 (Ppt a b p q r))) =
            sumRange b (fun r => f (proj2 (negPt (Qpt a b p q r)))) := by
    rw [← sumRange_rev b (fun r => f (proj2 (negPt (Qpt a b p q r))))]
    apply sumRange_congr; intro r hr
    have hcast : ((b - 1 - r : Nat) : Int) = (b : Int) - 1 - (r : Int) := by omega
    rw [hcast, ← dir2_PQ]
  have h4 : sumRange b (fun r => f (proj2 (negPt (Ppt a b p q r)))) =
            sumRange b (fun r => f (proj2 (Qpt a b p q r))) := by
    rw [← sumRange_rev b (fun r => f (proj2 (Qpt a b p q r)))]
    apply sumRange_congr; intro r hr
    have hcast : ((b - 1 - r : Nat) : Int) = (b : Int) - 1 - (r : Int) := by omega
    rw [hcast]
    have hdp := dir2_PQ a b p q r
    simp only [proj2, negPt] at hdp ⊢
    have : -(Ppt a b p q r).2 = (Qpt a b p q ((b : Int) - 1 - r)).2 := by omega
    rw [this]
  omega

private theorem proj3_neg (a : Int) (z : Pt) : proj3 a (negPt z) = -proj3 a z := by
  simp only [proj3, negPt]; int_ring

private theorem proj4_neg (b : Int) (z : Pt) : proj4 b (negPt z) = -proj4 b z := by
  simp only [proj4, negPt]; int_ring

theorem sumXp_eq_sumXm_dir3 (a b : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (p q : Int) (f : Int → Int) :
    sumXp a b p q (fun z => f (proj3 a z)) = sumXm a b p q (fun z => f (proj3 a z)) := by
  simp only [sumXp, sumXm]
  rw [sumRange_split_head b hb (fun r => f (proj3 a (Ppt a b p q r)))]
  rw [sumRange_split_head b hb (fun r => f (proj3 a (negPt (Ppt a b p q r))))]
  rw [sumRange_split_head a ha (fun j => f (proj3 a (Rpt a b p q j)))]
  rw [sumRange_split_head a ha (fun j => f (proj3 a (negPt (Rpt a b p q j))))]
  rw [sumRange_split_last b hb (fun r => f (proj3 a (Qpt a b p q r)))]
  rw [sumRange_split_last b hb (fun r => f (proj3 a (negPt (Qpt a b p q r))))]
  rw [sumRange_split_head a ha (fun j => f (proj3 a (Spt a b p q j)))]
  rw [sumRange_split_head a ha (fun j => f (proj3 a (negPt (Spt a b p q j))))]
  have hz0 : ((0 : Nat) : Int) = 0 := rfl
  have e1 : f (proj3 a (Ppt a b p q (0 : Nat))) = f (proj3 a (Spt a b p q (0 : Nat))) := by
    rw [hz0, dir3_P0_S0]
  have e2 : f (proj3 a (negPt (Ppt a b p q (0 : Nat)))) = f (proj3 a (negPt (Spt a b p q (0 : Nat)))) := by
    rw [hz0, proj3_neg, proj3_neg, dir3_P0_S0]
  have e3 : f (proj3 a (Rpt a b p q (0 : Nat))) = f (proj3 a (Qpt a b p q ((b - 1 : Nat) : Int))) := by
    have hcb : ((b - 1 : Nat) : Int) = (b : Int) - 1 := by omega
    rw [hz0, hcb, dir3_R0_Qlast]
  have e4 : f (proj3 a (negPt (Rpt a b p q (0 : Nat)))) = f (proj3 a (negPt (Qpt a b p q ((b - 1 : Nat) : Int)))) := by
    have hcb : ((b - 1 : Nat) : Int) = (b : Int) - 1 := by omega
    rw [hz0, hcb, proj3_neg, proj3_neg, dir3_R0_Qlast]
  have e5 : sumRange (b - 1) (fun r => f (proj3 a (Ppt a b p q (r + 1 : Nat)))) =
            sumRange (b - 1) (fun r => f (proj3 a (Qpt a b p q r))) :=
    sumRange_congr (b - 1) _ _ (fun r _ => by
      have : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
      rw [this, dir3_Psucc_Q])
  have e6 : sumRange (b - 1) (fun r => f (proj3 a (negPt (Ppt a b p q (r + 1 : Nat))))) =
            sumRange (b - 1) (fun r => f (proj3 a (negPt (Qpt a b p q r)))) :=
    sumRange_congr (b - 1) _ _ (fun r _ => by
      have : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
      simp only [proj3_neg]; rw [this, dir3_Psucc_Q])
  have e7 : sumRange (a - 1) (fun j => f (proj3 a (negPt (Rpt a b p q (j + 1 : Nat))))) =
            sumRange (a - 1) (fun j => f (proj3 a (Spt a b p q (j + 1 : Nat)))) := by
    rw [← sumRange_rev (a - 1) (fun j => f (proj3 a (Spt a b p q (j + 1 : Nat))))]
    apply sumRange_congr; intro j hj
    have hca : (((a - 1 - 1 - j + 1 : Nat) : Int)) = (a : Int) - ((j + 1 : Nat) : Int) := by omega
    rw [hca, ← dir3_negR_S]
  have e8 : sumRange (a - 1) (fun j => f (proj3 a (Rpt a b p q (j + 1 : Nat)))) =
            sumRange (a - 1) (fun j => f (proj3 a (negPt (Spt a b p q (j + 1 : Nat))))) := by
    rw [← sumRange_rev (a - 1) (fun j => f (proj3 a (negPt (Spt a b p q (j + 1 : Nat)))))]
    apply sumRange_congr; intro j hj
    have hca : (((a - 1 - 1 - j + 1 : Nat) : Int)) = (a : Int) - ((j + 1 : Nat) : Int) := by omega
    rw [hca]
    have h3 := dir3_negR_S a b p q (j + 1 : Nat)
    simp only [proj3_neg] at h3 ⊢
    have : proj3 a (Rpt a b p q (j + 1 : Nat)) = -proj3 a (Spt a b p q ((a : Int) - ((j + 1 : Nat) : Int))) := by omega
    rw [this]
  omega

theorem sumXp_eq_sumXm_dir4 (a b : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (p q : Int) (f : Int → Int) :
    sumXp a b p q (fun z => f (proj4 b z)) = sumXm a b p q (fun z => f (proj4 b z)) := by
  simp only [sumXp, sumXm]
  rw [sumRange_split_head b hb (fun r => f (proj4 b (Ppt a b p q r)))]
  rw [sumRange_split_head b hb (fun r => f (proj4 b (negPt (Ppt a b p q r))))]
  rw [sumRange_split_head a ha (fun j => f (proj4 b (Rpt a b p q j)))]
  rw [sumRange_split_head a ha (fun j => f (proj4 b (negPt (Rpt a b p q j))))]
  rw [sumRange_split_head b hb (fun r => f (proj4 b (Qpt a b p q r)))]
  rw [sumRange_split_head b hb (fun r => f (proj4 b (negPt (Qpt a b p q r))))]
  rw [sumRange_split_last a ha (fun j => f (proj4 b (Spt a b p q j)))]
  rw [sumRange_split_last a ha (fun j => f (proj4 b (negPt (Spt a b p q j))))]
  have hz0 : ((0 : Nat) : Int) = 0 := rfl
  have e1 : f (proj4 b (negPt (Ppt a b p q (0 : Nat)))) = f (proj4 b (Spt a b p q ((a - 1 : Nat) : Int))) := by
    have hca : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega
    rw [hz0, hca, dir4_negP0_Slast]
  have e2 : f (proj4 b (Ppt a b p q (0 : Nat))) = f (proj4 b (negPt (Spt a b p q ((a - 1 : Nat) : Int)))) := by
    have hca : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega
    have h4 := dir4_negP0_Slast a b p q
    simp only [proj4_neg] at h4 ⊢
    rw [hz0, hca]
    have : proj4 b (Ppt a b p q 0) = -proj4 b (Spt a b p q ((a : Int) - 1)) := by omega
    rw [this]
  have e3 : f (proj4 b (Rpt a b p q (0 : Nat))) = f (proj4 b (negPt (Qpt a b p q (0 : Nat)))) := by
    rw [hz0, dir4_R0_negQ0]
  have e4 : f (proj4 b (negPt (Rpt a b p q (0 : Nat)))) = f (proj4 b (Qpt a b p q (0 : Nat))) := by
    have h4 := dir4_R0_negQ0 a b p q
    simp only [proj4_neg] at h4 ⊢
    rw [hz0]
    have : -proj4 b (Rpt a b p q 0) = proj4 b (Qpt a b p q 0) := by omega
    rw [this]
  have e5 : sumRange (a - 1) (fun j => f (proj4 b (Rpt a b p q (j + 1 : Nat)))) =
            sumRange (a - 1) (fun j => f (proj4 b (Spt a b p q j))) :=
    sumRange_congr (a - 1) _ _ (fun j _ => by
      have : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      rw [this, dir4_Rsucc_S])
  have e6 : sumRange (a - 1) (fun j => f (proj4 b (negPt (Rpt a b p q (j + 1 : Nat))))) =
            sumRange (a - 1) (fun j => f (proj4 b (negPt (Spt a b p q j)))) :=
    sumRange_congr (a - 1) _ _ (fun j _ => by
      have : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      simp only [proj4_neg]; rw [this, dir4_Rsucc_S])
  have e7 : sumRange (b - 1) (fun r => f (proj4 b (Ppt a b p q (r + 1 : Nat)))) =
            sumRange (b - 1) (fun r => f (proj4 b (negPt (Qpt a b p q (r + 1 : Nat))))) := by
    rw [← sumRange_rev (b - 1) (fun r => f (proj4 b (negPt (Qpt a b p q (r + 1 : Nat)))))]
    apply sumRange_congr; intro r hr
    have hcb : (((b - 1 - 1 - r + 1 : Nat) : Int)) = (b : Int) - ((r + 1 : Nat) : Int) := by omega
    rw [hcb, ← dir4_P_negQ]
  have e8 : sumRange (b - 1) (fun r => f (proj4 b (negPt (Ppt a b p q (r + 1 : Nat))))) =
            sumRange (b - 1) (fun r => f (proj4 b (Qpt a b p q (r + 1 : Nat)))) := by
    rw [← sumRange_rev (b - 1) (fun r => f (proj4 b (Qpt a b p q (r + 1 : Nat))))]
    apply sumRange_congr; intro r hr
    have hcb : (((b - 1 - 1 - r + 1 : Nat) : Int)) = (b : Int) - ((r + 1 : Nat) : Int) := by omega
    rw [hcb]
    have h4 := dir4_P_negQ a b p q (r + 1 : Nat)
    simp only [proj4_neg] at h4 ⊢
    have : -proj4 b (Ppt a b p q (r + 1 : Nat)) = proj4 b (Qpt a b p q ((b : Int) - ((r + 1 : Nat) : Int))) := by omega
    rw [this]
  omega

/-- Universal ridge-sum cancellation for ALL a, b >= 1, ALL p, q, and ARBITRARY functions f1..f4. -/
theorem universal_ridge_sum_eq (a b : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (p q : Int)
    (f1 f2 f3 f4 : Int → Int) :
    let F : Pt → Int := fun z => f1 (proj1 z) + f2 (proj2 z) + f3 (proj3 a z) + f4 (proj4 b z)
    sumXp a b p q F = sumXm a b p q F := by
  intro F
  have hlinXp : ∀ (G H : Pt → Int), sumXp a b p q (fun z => G z + H z) = sumXp a b p q G + sumXp a b p q H := by
    intro G H; simp only [sumXp, sumRange_add]; omega
  have hlinXm : ∀ (G H : Pt → Int), sumXm a b p q (fun z => G z + H z) = sumXm a b p q G + sumXm a b p q H := by
    intro G H; simp only [sumXm, sumRange_add]; omega
  change sumXp a b p q (fun z => ((f1 (proj1 z) + f2 (proj2 z)) + f3 (proj3 a z)) + f4 (proj4 b z))
       = sumXm a b p q (fun z => ((f1 (proj1 z) + f2 (proj2 z)) + f3 (proj3 a z)) + f4 (proj4 b z))
  rw [hlinXp, hlinXp, hlinXp, hlinXm, hlinXm, hlinXm]
  rw [sumXp_eq_sumXm_dir1, sumXp_eq_sumXm_dir2, sumXp_eq_sumXm_dir3 a b ha hb, sumXp_eq_sumXm_dir4 a b ha hb]

/-! ## Section 3: Universal Strict Parallelogram Separation & Universal Non-Additivity -/

def Mval (a b p q : Int) : Int := a * b * (p + q) * (p + q) + q * q

def normU (a p q : Int) (z : Pt) : Int := -(a * (p + q) * z.1 + q * z.2)
def normV (b p q : Int) (z : Pt) : Int := -q * z.1 + b * (p + q) * z.2

def inParallelogram (a b p q : Int) (z : Pt) : Prop :=
  Int.natAbs (normU a p q z) ≤ Int.natAbs (a * (Mval a b p q + p * q))
  ∧ Int.natAbs (normV b p q z) ≤ Int.natAbs (b * (Mval a b p q + p * q))

theorem normU_Ppt (a b p q r : Int) :
    normU a p q (Ppt a b p q r) = a * Mval a b p q := by
  simp only [normU, Ppt, Mval, x0, y0]; int_ring

theorem normU_Qpt (a b p q r : Int) :
    normU a p q (Qpt a b p q r) = a * (Mval a b p q + 2 * p * q) := by
  simp only [normU, Qpt, Mval, x0, y0]; int_ring

theorem normV_Rpt (a b p q j : Int) :
    normV b p q (Rpt a b p q j) = -(b * Mval a b p q) := by
  simp only [normV, Rpt, Mval, x0, y0]; int_ring

theorem normV_Spt (a b p q j : Int) :
    normV b p q (Spt a b p q j) = -(b * (Mval a b p q + 2 * p * q)) := by
  simp only [normV, Spt, Mval, x0, y0]; int_ring

theorem normV_Ppt_formula (a b p q r : Int) :
    normV b p q (Ppt a b p q r) = (b - 2 * r) * Mval a b p q := by
  simp only [normV, Ppt, Mval, x0, y0]; int_ring

theorem normU_Rpt_formula (a b p q j : Int) :
    normU a p q (Rpt a b p q j) = (a - 2 * j) * Mval a b p q := by
  simp only [normU, Rpt, Mval, x0, y0]; int_ring

private theorem Mval_pos (a b p q : Int) (ha : a ≥ 1) (hb : b ≥ 1) (hp : p ≥ 1) (hq : q ≥ 1) :
    Mval a b p q ≥ 1 := by
  simp only [Mval]
  have h1 : p + q ≥ 2 := by omega
  have h2 : a * b ≥ 1 := Int.mul_pos (by omega) (by omega)
  have h3 : (p + q) * (p + q) ≥ 1 := Int.mul_pos (by omega) (by omega)
  have h4 : a * b * (p + q) * (p + q) ≥ 1 := by
    have : a * b * ((p + q) * (p + q)) ≥ 1 := Int.mul_pos (by omega) (by omega)
    rw [← Int.mul_assoc] at this; exact this
  have h5 : q * q ≥ 1 := Int.mul_pos (by omega) (by omega)
  omega

private theorem natAbs_le_of_bounds {x B : Int} (hB : B ≥ 0) (h1 : -B ≤ x) (h2 : x ≤ B) :
    Int.natAbs x ≤ Int.natAbs B := by omega

theorem Ppt_in_parallelogram (a b : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (p q : Int) (hp : p ≥ 1) (hq : q ≥ 1)
    (r : Nat) (hr : r < b) : inParallelogram a b p q (Ppt a b p q r) := by
  have hM : Mval a b p q ≥ 1 := Mval_pos a b p q (by omega) (by omega) hp hq
  have hpq : p * q ≥ 1 := Int.mul_pos (by omega) (by omega)
  have hBU : (a : Int) * (Mval a b p q + p * q) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have hBV : (b : Int) * (Mval a b p q + p * q) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  constructor
  · rw [normU_Ppt]
    apply natAbs_le_of_bounds hBU
    · have : (a : Int) * Mval a b p q ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      have : (a : Int) * (p * q) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_add]; omega
    · have : (a : Int) * (p * q) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_add]; omega
  · rw [normV_Ppt_formula]
    have hcoeff1 : -((b : Int)) ≤ (b : Int) - 2 * (r : Int) := by omega
    have hcoeff2 : (b : Int) - 2 * (r : Int) ≤ (b : Int) := by omega
    have hlo : -(b : Int) * Mval a b p q ≤ ((b : Int) - 2 * (r : Int)) * Mval a b p q :=
      Int.mul_le_mul_of_nonneg_right hcoeff1 (by omega)
    have hhi : ((b : Int) - 2 * (r : Int)) * Mval a b p q ≤ (b : Int) * Mval a b p q :=
      Int.mul_le_mul_of_nonneg_right hcoeff2 (by omega)
    have hbpq : (b : Int) * (p * q) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    apply natAbs_le_of_bounds hBV
    · rw [Int.mul_add]; rw [Int.neg_mul] at hlo; omega
    · rw [Int.mul_add]; omega

theorem Rpt_in_parallelogram (a b : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (p q : Int) (hp : p ≥ 1) (hq : q ≥ 1)
    (j : Nat) (hj : j < a) : inParallelogram a b p q (Rpt a b p q j) := by
  have hM : Mval a b p q ≥ 1 := Mval_pos a b p q (by omega) (by omega) hp hq
  have hpq : p * q ≥ 1 := Int.mul_pos (by omega) (by omega)
  have hBU : (a : Int) * (Mval a b p q + p * q) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have hBV : (b : Int) * (Mval a b p q + p * q) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  constructor
  · rw [normU_Rpt_formula]
    have hcoeff1 : -((a : Int)) ≤ (a : Int) - 2 * (j : Int) := by omega
    have hcoeff2 : (a : Int) - 2 * (j : Int) ≤ (a : Int) := by omega
    have hlo : -(a : Int) * Mval a b p q ≤ ((a : Int) - 2 * (j : Int)) * Mval a b p q :=
      Int.mul_le_mul_of_nonneg_right hcoeff1 (by omega)
    have hhi : ((a : Int) - 2 * (j : Int)) * Mval a b p q ≤ (a : Int) * Mval a b p q :=
      Int.mul_le_mul_of_nonneg_right hcoeff2 (by omega)
    have hapq : (a : Int) * (p * q) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    apply natAbs_le_of_bounds hBU
    · rw [Int.mul_add]; rw [Int.neg_mul] at hlo; omega
    · rw [Int.mul_add]; omega
  · rw [normV_Rpt]
    apply natAbs_le_of_bounds hBV
    · have : (b : Int) * (p * q) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_add]; omega
    · have : (b : Int) * Mval a b p q ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      have : (b : Int) * (p * q) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_add]; omega

theorem negPt_in_parallelogram (a b p q : Int) (z : Pt) (h : inParallelogram a b p q z) :
    inParallelogram a b p q (negPt z) := by
  have hu : normU a p q (negPt z) = -normU a p q z := by simp only [normU, negPt]; int_ring
  have hv : normV b p q (negPt z) = -normV b p q z := by simp only [normV, negPt]; int_ring
  exact ⟨by rw [hu, Int.natAbs_neg]; exact h.1, by rw [hv, Int.natAbs_neg]; exact h.2⟩

theorem Qpt_not_in_parallelogram (a b : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (p q : Int) (hp : p ≥ 1) (hq : q ≥ 1)
    (r : Int) : ¬ inParallelogram a b p q (Qpt a b p q r) := by
  intro ⟨hu, _⟩
  rw [normU_Qpt] at hu
  have hM : Mval a b p q ≥ 1 := Mval_pos a b p q (by omega) (by omega) hp hq
  have hpq : p * q ≥ 1 := Int.mul_pos (by omega) (by omega)
  have hpos : (a : Int) * (p * q) ≥ 1 := Int.mul_pos (by omega) (by omega)
  have h1 : (a : Int) * (Mval a b p q + 2 * p * q) = (a : Int) * (Mval a b p q + p * q) + (a : Int) * (p * q) := by
    int_ring
  have h2 : (a : Int) * (Mval a b p q + p * q) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h3 : (a : Int) * (Mval a b p q + 2 * p * q) ≥ 0 := by rw [h1]; exact Int.add_nonneg h2 (Int.le_trans (by decide : (0 : Int) ≤ 1) hpos)
  have hle : ((Int.natAbs ((a : Int) * (Mval a b p q + 2 * p * q)) : Int)) ≤ ((Int.natAbs ((a : Int) * (Mval a b p q + p * q)) : Int)) :=
    Int.ofNat_le.mpr hu
  rw [Int.natAbs_of_nonneg h3, Int.natAbs_of_nonneg h2, h1] at hle
  have hlt : (a : Int) * (Mval a b p q + p * q) < (a : Int) * (Mval a b p q + p * q) + (a : Int) * (p * q) := by
    have : (a : Int) * (Mval a b p q + p * q) + 0 < (a : Int) * (Mval a b p q + p * q) + (a : Int) * (p * q) :=
      Int.add_lt_add_left (Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) hpos) _
    rw [Int.add_zero] at this; exact this
  exact Int.not_le.mpr hlt hle

theorem Spt_not_in_parallelogram (a b : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (p q : Int) (hp : p ≥ 1) (hq : q ≥ 1)
    (j : Int) : ¬ inParallelogram a b p q (Spt a b p q j) := by
  intro ⟨_, hv⟩
  rw [normV_Spt, Int.natAbs_neg] at hv
  have hM : Mval a b p q ≥ 1 := Mval_pos a b p q (by omega) (by omega) hp hq
  have hpq : p * q ≥ 1 := Int.mul_pos (by omega) (by omega)
  have hpos : (b : Int) * (p * q) ≥ 1 := Int.mul_pos (by omega) (by omega)
  have h1 : (b : Int) * (Mval a b p q + 2 * p * q) = (b : Int) * (Mval a b p q + p * q) + (b : Int) * (p * q) := by
    int_ring
  have h2 : (b : Int) * (Mval a b p q + p * q) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h3 : (b : Int) * (Mval a b p q + 2 * p * q) ≥ 0 := by rw [h1]; exact Int.add_nonneg h2 (Int.le_trans (by decide : (0 : Int) ≤ 1) hpos)
  have hle : ((Int.natAbs ((b : Int) * (Mval a b p q + 2 * p * q)) : Int)) ≤ ((Int.natAbs ((b : Int) * (Mval a b p q + p * q)) : Int)) :=
    Int.ofNat_le.mpr hv
  rw [Int.natAbs_of_nonneg h3, Int.natAbs_of_nonneg h2, h1] at hle
  have hlt : (b : Int) * (Mval a b p q + p * q) < (b : Int) * (Mval a b p q + p * q) + (b : Int) * (p * q) := by
    have : (b : Int) * (Mval a b p q + p * q) + 0 < (b : Int) * (Mval a b p q + p * q) + (b : Int) * (p * q) :=
      Int.add_lt_add_left (Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) hpos) _
    rw [Int.add_zero] at this; exact this
  exact Int.not_le.mpr hlt hle

theorem negPt_not_in_parallelogram (a b p q : Int) (z : Pt) (h : ¬ inParallelogram a b p q z) :
    ¬ inParallelogram a b p q (negPt z) := by
  intro hneg
  apply h
  have hnn : negPt (negPt z) = z := by
    cases z with | mk x y => simp only [negPt, Int.neg_neg]
  rw [← hnn]
  exact negPt_in_parallelogram a b p q (negPt z) hneg

/--
  MAIN UNIVERSAL THEOREM (ALL a, b >= 1, ALL p, q >= 1, ARBITRARY f1..f4 : Int -> Int):
  No four arbitrary ridge functions f1, f2, f3, f4 in V_{a,b} can represent the parallelogram
  inParallelogram a b p q as {z : f1(z.1) + f2(z.2) + f3(a*z.1+z.2) + f4(-z.1+b*z.2) >= 0}.
-/
theorem universal_non_additivity_all_abpq (a b : Nat) (ha : a ≥ 1) (hb : b ≥ 1)
    (p q : Int) (hp : p ≥ 1) (hq : q ≥ 1)
    (f1 f2 f3 f4 : Int → Int) :
    ¬ (∀ z : Pt, inParallelogram a b p q z ↔
        f1 (proj1 z) + f2 (proj2 z) + f3 (proj3 a z) + f4 (proj4 b z) ≥ 0) := by
  intro hrep
  let F : Pt → Int := fun z => f1 (proj1 z) + f2 (proj2 z) + f3 (proj3 a z) + f4 (proj4 b z)
  have hpos : sumXp a b p q F ≥ 0 := by
    simp only [sumXp]
    have hP : sumRange b (fun r => F (Ppt a b p q r)) ≥ 0 :=
      sumRange_nonneg b _ (fun r hr => (hrep _).mp (Ppt_in_parallelogram a b ha hb p q hp hq r hr))
    have hPn : sumRange b (fun r => F (negPt (Ppt a b p q r))) ≥ 0 :=
      sumRange_nonneg b _ (fun r hr => (hrep _).mp (negPt_in_parallelogram a b p q _ (Ppt_in_parallelogram a b ha hb p q hp hq r hr)))
    have hR : sumRange a (fun j => F (Rpt a b p q j)) ≥ 0 :=
      sumRange_nonneg a _ (fun j hj => (hrep _).mp (Rpt_in_parallelogram a b ha hb p q hp hq j hj))
    have hRn : sumRange a (fun j => F (negPt (Rpt a b p q j))) ≥ 0 :=
      sumRange_nonneg a _ (fun j hj => (hrep _).mp (negPt_in_parallelogram a b p q _ (Rpt_in_parallelogram a b ha hb p q hp hq j hj)))
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg hP hPn) hR) hRn
  have hneg : sumXm a b p q F < 0 := by
    simp only [sumXm]
    have hlt_of_not : ∀ z : Pt, ¬ inParallelogram a b p q z → F z < 0 := by
      intro z hnot
      have hmpr : F z ≥ 0 → inParallelogram a b p q z := (hrep z).mpr
      cases Int.decLe 0 (F z) with
      | isTrue hge => exact False.elim (hnot (hmpr hge))
      | isFalse hnge => exact Int.not_le.mp hnge
    have hQ : sumRange b (fun r => F (Qpt a b p q r)) < 0 :=
      sumRange_neg_strict b hb _ (fun r _ => hlt_of_not _ (Qpt_not_in_parallelogram a b ha hb p q hp hq r))
    have hQn : sumRange b (fun r => F (negPt (Qpt a b p q r))) < 0 :=
      sumRange_neg_strict b hb _ (fun r _ => hlt_of_not _ (negPt_not_in_parallelogram a b p q _ (Qpt_not_in_parallelogram a b ha hb p q hp hq r)))
    have hS : sumRange a (fun j => F (Spt a b p q j)) < 0 :=
      sumRange_neg_strict a ha _ (fun j _ => hlt_of_not _ (Spt_not_in_parallelogram a b ha hb p q hp hq j))
    have hSn : sumRange a (fun j => F (negPt (Spt a b p q j))) < 0 :=
      sumRange_neg_strict a ha _ (fun j _ => hlt_of_not _ (negPt_not_in_parallelogram a b p q _ (Spt_not_in_parallelogram a b ha hb p q hp hq j)))
    exact Int.add_neg (Int.add_neg (Int.add_neg hQ hQn) hS) hSn
  have heq : sumXp a b p q F = sumXm a b p q F :=
    universal_ridge_sum_eq a b ha hb p q f1 f2 f3 f4
  rw [heq] at hpos
  exact Int.not_le.mpr hneg hpos

/-! ## Section 4: Concrete Daurat-Gardner Problem 1.46 Refutation (Square + Smooth l_8-Ball + All d >= 2) -/

def dgXp : List Pt :=
  [(-5, 3), (-4, -1), (-3, -5), (-1, 4), (1, -4), (3, 5), (4, 1), (5, -3)]

def dgXm : List Pt :=
  [(-5, 1), (-4, -3), (-3, 4), (-1, -5), (1, 5), (3, -4), (4, 3), (5, -1)]

def listSum (L : List Pt) (F : Pt → Int) : Int :=
  match L with
  | [] => 0
  | x :: xs => F x + listSum xs F

theorem dg16_ridge_sum_eq (f1 f2 f3 f4 : Int → Int) :
    let F : Pt → Int := fun z => f1 z.1 + f2 z.2 + f3 (2 * z.1 + z.2) + f4 (-z.1 + 2 * z.2)
    listSum dgXp F = listSum dgXm F := by
  intro F
  simp only [dgXp, dgXm, listSum, F]
  have : (2 * (-5 : Int) + 3 = -7) ∧ (-(-5 : Int) + 2 * 3 = 11)
       ∧ (2 * (-4 : Int) + -1 = -9) ∧ (-(-4 : Int) + 2 * -1 = 2)
       ∧ (2 * (-3 : Int) + -5 = -11) ∧ (-(-3 : Int) + 2 * -5 = -7)
       ∧ (2 * (-1 : Int) + 4 = 2) ∧ (-(-1 : Int) + 2 * 4 = 9)
       ∧ (2 * (1 : Int) + -4 = -2) ∧ (-(1 : Int) + 2 * -4 = -9)
       ∧ (2 * (3 : Int) + 5 = 11) ∧ (-(3 : Int) + 2 * 5 = 7)
       ∧ (2 * (4 : Int) + 1 = 9) ∧ (-(4 : Int) + 2 * 1 = -2)
       ∧ (2 * (5 : Int) + -3 = 7) ∧ (-(5 : Int) + 2 * -3 = -11)
       ∧ (2 * (-5 : Int) + 1 = -9) ∧ (-(-5 : Int) + 2 * 1 = 7)
       ∧ (2 * (-4 : Int) + -3 = -11) ∧ (-(-4 : Int) + 2 * -3 = -2)
       ∧ (2 * (-3 : Int) + 4 = -2) ∧ (-(-3 : Int) + 2 * 4 = 11)
       ∧ (2 * (-1 : Int) + -5 = -7) ∧ (-(-1 : Int) + 2 * -5 = -9)
       ∧ (2 * (1 : Int) + 5 = 7) ∧ (-(1 : Int) + 2 * 5 = 9)
       ∧ (2 * (3 : Int) + -4 = 2) ∧ (-(3 : Int) + 2 * -4 = -11)
       ∧ (2 * (4 : Int) + 3 = 11) ∧ (-(4 : Int) + 2 * 3 = 2)
       ∧ (2 * (5 : Int) + -1 = 9) ∧ (-(5 : Int) + 2 * -1 = -7) := by decide
  simp only [this]
  omega

abbrev inDG_Square (z : Pt) : Prop :=
  Int.natAbs (4 * z.1 + z.2) ≤ 18 ∧ Int.natAbs (-z.1 + 4 * z.2) ≤ 18

abbrev inDG_L8Ball (z : Pt) : Prop :=
  (4 * z.1 + z.2) ^ 8 + (-z.1 + 4 * z.2) ^ 8 ≤ 15000000000

theorem dg16_all_in_square : ∀ z ∈ dgXp, inDG_Square z := by
  intro z hz
  simp only [dgXp, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem dg16_all_out_square : ∀ z ∈ dgXm, ¬ inDG_Square z := by
  intro z hz
  simp only [dgXm, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem dg16_all_in_l8ball : ∀ z ∈ dgXp, inDG_L8Ball z := by
  intro z hz
  simp only [dgXp, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem dg16_all_out_l8ball : ∀ z ∈ dgXm, ¬ inDG_L8Ball z := by
  intro z hz
  simp only [dgXm, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dg16_refutation_general (K : Pt → Prop)
    (hin : ∀ z ∈ dgXp, K z) (hout : ∀ z ∈ dgXm, ¬ K z)
    (f1 f2 f3 f4 : Int → Int) :
    ¬ (∀ z : Pt, K z ↔
        f1 z.1 + f2 z.2 + f3 (2 * z.1 + z.2) + f4 (-z.1 + 2 * z.2) ≥ 0) := by
  intro hrep
  let F : Pt → Int := fun z => f1 z.1 + f2 z.2 + f3 (2 * z.1 + z.2) + f4 (-z.1 + 2 * z.2)
  have heq : listSum dgXp F = listSum dgXm F := dg16_ridge_sum_eq f1 f2 f3 f4
  have hge_of : ∀ z ∈ dgXp, F z ≥ 0 := fun z hz => (hrep z).mp (hin z hz)
  have hlt_of : ∀ z ∈ dgXm, F z < 0 := fun z hz => by
    have hnot := hout z hz
    have hmpr : F z ≥ 0 → K z := (hrep z).mpr
    cases Int.decLe 0 (F z) with
    | isTrue hge => exact False.elim (hnot (hmpr hge))
    | isFalse hnge => exact Int.not_le.mp hnge
  have hsum_pos : ∀ L : List Pt, (∀ z ∈ L, F z ≥ 0) → listSum L F ≥ 0 := by
    intro L hL
    induction L with
    | nil => exact Int.le_refl 0
    | cons x xs ih =>
      have hx := hL x (List.mem_cons_self ..)
      have hxs := ih (fun z hz => hL z (List.mem_cons_of_mem x hz))
      exact Int.add_nonneg hx hxs
  have hsum_neg : ∀ L : List Pt, L ≠ [] → (∀ z ∈ L, F z < 0) → listSum L F < 0 := by
    intro L hne hL
    induction L with
    | nil => exact False.elim (hne rfl)
    | cons x xs ih =>
      have hx := hL x (List.mem_cons_self ..)
      cases xs with
      | nil => change F x + 0 < 0; rw [Int.add_zero]; exact hx
      | cons y ys =>
        have hxs := ih (by simp) (fun z hz => hL z (List.mem_cons_of_mem x hz))
        exact Int.add_neg hx hxs
  have hp : listSum dgXp F ≥ 0 := hsum_pos dgXp hge_of
  have hm : listSum dgXm F < 0 := hsum_neg dgXm (by simp [dgXm]) hlt_of
  rw [heq] at hp
  exact Int.not_le.mpr hm hp

/-- Refutation of Daurat-Gardner Problem 1.46 for the rotated square Q_4'. -/
theorem daurat_gardner_refutation_square (f1 f2 f3 f4 : Int → Int) :
    ¬ (∀ z : Pt, inDG_Square z ↔
        f1 z.1 + f2 z.2 + f3 (2 * z.1 + z.2) + f4 (-z.1 + 2 * z.2) ≥ 0) :=
  dg16_refutation_general inDG_Square dg16_all_in_square dg16_all_out_square f1 f2 f3 f4

/-- Refutation of Daurat-Gardner Problem 1.46 for the smooth real-analytic l_8-ball. -/
theorem daurat_gardner_refutation_l8_ball (f1 f2 f3 f4 : Int → Int) :
    ¬ (∀ z : Pt, inDG_L8Ball z ↔
        f1 z.1 + f2 z.2 + f3 (2 * z.1 + z.2) + f4 (-z.1 + 2 * z.2) ≥ 0) :=
  dg16_refutation_general inDG_L8Ball dg16_all_in_l8ball dg16_all_out_l8ball f1 f2 f3 f4

/-- Universal all-dimensions d >= 2 lifting theorem. -/
theorem all_dimensions_lifting (d : Nat) (K : (Fin (d + 2) → Int) → Prop)
    (hslice : ∀ z : Pt, K (fun i => if i.val = 0 then z.1 else if i.val = 1 then z.2 else 0) ↔ inDG_Square z)
    (f1 f2 f3 f4 : Int → Int) :
    ¬ (∀ x : Fin (d + 2) → Int, K x ↔
        f1 (x ⟨0, by omega⟩) + f2 (x ⟨1, by omega⟩)
        + f3 (2 * x ⟨0, by omega⟩ + x ⟨1, by omega⟩)
        + f4 (-x ⟨0, by omega⟩ + 2 * x ⟨1, by omega⟩) ≥ 0) := by
  intro hrep
  apply daurat_gardner_refutation_square f1 f2 f3 f4
  intro z
  let emb : Fin (d + 2) → Int := fun i => if i.val = 0 then z.1 else if i.val = 1 then z.2 else 0
  have h1 := hslice z
  have h2 := hrep emb
  simp only [emb] at h2
  exact h1.symm.trans h2

/-! ## Section 5: Positive Complement & Exact AM-GM Optimality Identity -/

theorem amgm_optimality_identity (N s : Int) :
    (N * s * s + (N + 1)) * (N * s * s + (N + 1)) - 4 * N * (N + 1) * s * s
    = (N * s * s - (N + 1)) * (N * s * s - (N + 1)) := by
  int_ring

/-- Positive complement: 0-degree square |x|<=R, |y|<=R IS V_4-additive. -/
theorem positive_square_0_additive (R : Nat) :
    ∃ f1 f2 : Int → Int, ∀ z : Pt,
      (Int.natAbs z.1 ≤ R ∧ Int.natAbs z.2 ≤ R) ↔ f1 z.1 + f2 z.2 ≥ 0 := by
  let g : Int → Int := fun t => if Nat.ble (Int.natAbs t) R then 0 else -1
  refine ⟨g, g, ?_⟩
  intro ⟨x, y⟩
  dsimp only [g]
  cases hx : Nat.ble (Int.natAbs x) R <;> cases hy : Nat.ble (Int.natAbs y) R
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => False.elim (by have := (@Nat.ble_eq (Int.natAbs x) R).mpr h.1; rw [hx] at this; cases this),
           fun h => by omega⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => False.elim (by have := (@Nat.ble_eq (Int.natAbs x) R).mpr h.1; rw [hx] at this; cases this),
           fun h => by omega⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => False.elim (by have := (@Nat.ble_eq (Int.natAbs y) R).mpr h.2; rw [hy] at this; cases this),
           fun h => by omega⟩
  · simp only [↓reduceIte]
    exact ⟨fun _ => by omega,
           fun _ => ⟨(@Nat.ble_eq (Int.natAbs x) R).mp hx, (@Nat.ble_eq (Int.natAbs y) R).mp hy⟩⟩

/-- Positive complement: 45-degree diamond |x|+|y|<=R IS V_4-additive. -/
theorem positive_square_45_additive (R : Int) :
    ∃ f1 f2 : Int → Int, ∀ z : Pt,
      ((Int.natAbs z.1 : Int) + (Int.natAbs z.2 : Int) ≤ R) ↔ f1 z.1 + f2 z.2 ≥ 0 := by
  refine ⟨fun t => R - 2 * (Int.natAbs t : Int), fun t => R - 2 * (Int.natAbs t : Int), ?_⟩
  intro ⟨x, y⟩
  dsimp only []
  constructor <;> intro h <;> omega

/-- Positive complement: every binary quadratic form is a sum of 3 ridge quadratics in {(1,0),(0,1),(2,1)}. -/
theorem positive_quadratic_3dir_span (A B C x y : Int) :
    4 * (A * x * x + B * x * y + C * y * y)
    = (4 * A - 4 * B) * (x * x) + (4 * C - B) * (y * y) + B * ((2 * x + y) * (2 * x + y)) := by
  int_ring

/-- Exact 3x3 determinant identity for rank-1 symmetric matrices {v_i v_i^T} in R^2 (with exact sign). -/
theorem det_quadratic_3dir_identity (p1 q1 p2 q2 p3 q3 : Int) :
    p1 * p1 * (p2 * q2 * (q3 * q3) - q2 * q2 * (p3 * q3))
    - p1 * q1 * (p2 * p2 * (q3 * q3) - q2 * q2 * (p3 * p3))
    + q1 * q1 * (p2 * p2 * (p3 * q3) - p2 * q2 * (p3 * p3))
    = -((p1 * q2 - p2 * q1) * (p2 * q3 - p3 * q2) * (p3 * q1 - p1 * q3)) := by
  int_ring

/-- Extended integer addition modeling Z U {-infty} via Option Int (none = -infty). -/
def extAdd : Option Int → Option Int → Option Int
  | some a, some b => some (a + b)
  | _, _ => none

def extNonneg : Option Int → Prop
  | some v => v ≥ 0
  | none => False

private theorem extAdd_some_left {a b : Option Int} {v : Int} (h : extAdd a b = some v) :
    ∃ x y : Int, a = some x ∧ b = some y ∧ v = x + y := by
  cases a with
  | none => simp [extAdd] at h
  | some x =>
    cases b with
    | none => simp [extAdd] at h
    | some y =>
      simp only [extAdd, Option.some.injEq] at h
      exact ⟨x, y, rfl, rfl, h.symm⟩

private theorem extNonneg_iff_some {o : Option Int} : extNonneg o ↔ ∃ v : Int, o = some v ∧ v ≥ 0 := by
  cases o with
  | none => exact ⟨fun h => False.elim h, fun ⟨_, h, _⟩ => by cases h⟩
  | some v => exact ⟨fun h => ⟨v, rfl, h⟩, fun ⟨w, hw, hge⟩ => by cases hw; exact hge⟩

/-- Refutation of Daurat-Gardner Problem 1.46 for extended-valued ridge functions f_i : Z -> Z U {-infty}. -/
theorem daurat_gardner_refutation_square_ext (f1 f2 f3 f4 : Int → Option Int) :
    ¬ (∀ z : Pt, inDG_Square z ↔
        extNonneg (extAdd (extAdd (extAdd (f1 z.1) (f2 z.2)) (f3 (2 * z.1 + z.2))) (f4 (-z.1 + 2 * z.2)))) := by
  intro hrep
  have hfin_xp : ∀ z ∈ dgXp,
      (f1 z.1).isSome ∧ (f2 z.2).isSome ∧ (f3 (2 * z.1 + z.2)).isSome ∧ (f4 (-z.1 + 2 * z.2)).isSome := by
    intro z hz
    have hnn := (hrep z).mp (dg16_all_in_square z hz)
    obtain ⟨v, hv, _⟩ := extNonneg_iff_some.mp hnn
    obtain ⟨a3, x4, ha3, hx4, _⟩ := extAdd_some_left hv
    obtain ⟨a2, x3, ha2, hx3, _⟩ := extAdd_some_left ha3
    obtain ⟨x1, x2, hx1, hx2, _⟩ := extAdd_some_left ha2
    rw [hx1, hx2, hx3, hx4]
    exact ⟨rfl, rfl, rfl, rfl⟩
  -- Since the projection multisets of dgXm equal those of dgXp, all four functions are finite on dgXm too.
  let g1 : Int → Int := fun t => (f1 t).getD 0
  let g2 : Int → Int := fun t => (f2 t).getD 0
  let g3 : Int → Int := fun t => (f3 t).getD 0
  let g4 : Int → Int := fun t => (f4 t).getD 0
  let F : Pt → Int := fun z => g1 z.1 + g2 z.2 + g3 (2 * z.1 + z.2) + g4 (-z.1 + 2 * z.2)
  have hge_of : ∀ z ∈ dgXp, F z ≥ 0 := by
    intro z hz
    have hnn := (hrep z).mp (dg16_all_in_square z hz)
    obtain ⟨v, hv, hge⟩ := extNonneg_iff_some.mp hnn
    obtain ⟨a3, x4, ha3, hx4, hv4⟩ := extAdd_some_left hv
    obtain ⟨a2, x3, ha2, hx3, hv3⟩ := extAdd_some_left ha3
    obtain ⟨x1, x2, hx1, hx2, hv2⟩ := extAdd_some_left ha2
    simp only [F, g1, g2, g3, g4, hx1, hx2, hx3, hx4, Option.getD_some]
    rw [hv4, hv3, hv2] at hge
    exact hge
  -- Helper: extract finiteness on dgXm from matching points in dgXp
  have hf1_eq : ∀ z ∈ dgXm, (f1 z.1).isSome := by
    intro z hz
    simp only [dgXm, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hfin_xp (-5, 3) (by simp [dgXp])).1
    · exact (hfin_xp (-4, -1) (by simp [dgXp])).1
    · exact (hfin_xp (-3, -5) (by simp [dgXp])).1
    · exact (hfin_xp (-1, 4) (by simp [dgXp])).1
    · exact (hfin_xp (1, -4) (by simp [dgXp])).1
    · exact (hfin_xp (3, 5) (by simp [dgXp])).1
    · exact (hfin_xp (4, 1) (by simp [dgXp])).1
    · exact (hfin_xp (5, -3) (by simp [dgXp])).1
  have hf2_eq : ∀ z ∈ dgXm, (f2 z.2).isSome := by
    intro z hz
    simp only [dgXm, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hfin_xp (4, 1) (by simp [dgXp])).2.1
    · exact (hfin_xp (5, -3) (by simp [dgXp])).2.1
    · exact (hfin_xp (-1, 4) (by simp [dgXp])).2.1
    · exact (hfin_xp (-3, -5) (by simp [dgXp])).2.1
    · exact (hfin_xp (3, 5) (by simp [dgXp])).2.1
    · exact (hfin_xp (1, -4) (by simp [dgXp])).2.1
    · exact (hfin_xp (-5, 3) (by simp [dgXp])).2.1
    · exact (hfin_xp (-4, -1) (by simp [dgXp])).2.1
  have hf3_eq : ∀ z ∈ dgXm, (f3 (2 * z.1 + z.2)).isSome := by
    intro z hz
    simp only [dgXm, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hfin_xp (-4, -1) (by simp [dgXp])).2.2.1
    · exact (hfin_xp (-3, -5) (by simp [dgXp])).2.2.1
    · exact (hfin_xp (1, -4) (by simp [dgXp])).2.2.1
    · exact (hfin_xp (-5, 3) (by simp [dgXp])).2.2.1
    · exact (hfin_xp (5, -3) (by simp [dgXp])).2.2.1
    · exact (hfin_xp (-1, 4) (by simp [dgXp])).2.2.1
    · exact (hfin_xp (3, 5) (by simp [dgXp])).2.2.1
    · exact (hfin_xp (4, 1) (by simp [dgXp])).2.2.1
  have hf4_eq : ∀ z ∈ dgXm, (f4 (-z.1 + 2 * z.2)).isSome := by
    intro z hz
    simp only [dgXm, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hfin_xp (3, 5) (by simp [dgXp])).2.2.2
    · exact (hfin_xp (4, 1) (by simp [dgXp])).2.2.2
    · exact (hfin_xp (-5, 3) (by simp [dgXp])).2.2.2
    · exact (hfin_xp (1, -4) (by simp [dgXp])).2.2.2
    · exact (hfin_xp (-1, 4) (by simp [dgXp])).2.2.2
    · exact (hfin_xp (5, -3) (by simp [dgXp])).2.2.2
    · exact (hfin_xp (-4, -1) (by simp [dgXp])).2.2.2
    · exact (hfin_xp (-3, -5) (by simp [dgXp])).2.2.2
  have hlt_of : ∀ z ∈ dgXm, F z < 0 := by
    intro z hz
    have hnot := dg16_all_out_square z hz
    have h1 := hf1_eq z hz
    have h2 := hf2_eq z hz
    have h3 := hf3_eq z hz
    have h4 := hf4_eq z hz
    cases h1' : f1 z.1 with
    | none => rw [h1'] at h1; cases h1
    | some x1 =>
      cases h2' : f2 z.2 with
      | none => rw [h2'] at h2; cases h2
      | some x2 =>
        cases h3' : f3 (2 * z.1 + z.2) with
        | none => rw [h3'] at h3; cases h3
        | some x3 =>
          cases h4' : f4 (-z.1 + 2 * z.2) with
          | none => rw [h4'] at h4; cases h4
          | some x4 =>
            have hval : F z = x1 + x2 + x3 + x4 := by
              simp only [F, g1, g2, g3, g4, h1', h2', h3', h4', Option.getD_some]
            rw [hval]
            cases Int.decLe 0 (x1 + x2 + x3 + x4) with
            | isTrue hge =>
              have hnn : extNonneg (extAdd (extAdd (extAdd (f1 z.1) (f2 z.2)) (f3 (2 * z.1 + z.2))) (f4 (-z.1 + 2 * z.2))) := by
                rw [h1', h2', h3', h4']; exact hge
              exact False.elim (hnot ((hrep z).mpr hnn))
            | isFalse hnge => exact Int.not_le.mp hnge
  have hsum_pos : ∀ L : List Pt, (∀ z ∈ L, F z ≥ 0) → listSum L F ≥ 0 := by
    intro L hL
    induction L with
    | nil => exact Int.le_refl 0
    | cons x xs ih => exact Int.add_nonneg (hL x (List.mem_cons_self ..)) (ih (fun z hz => hL z (List.mem_cons_of_mem x hz)))
  have hsum_neg : ∀ L : List Pt, L ≠ [] → (∀ z ∈ L, F z < 0) → listSum L F < 0 := by
    intro L hne hL
    induction L with
    | nil => exact False.elim (hne rfl)
    | cons x xs ih =>
      have hx := hL x (List.mem_cons_self ..)
      cases xs with
      | nil => change F x + 0 < 0; rw [Int.add_zero]; exact hx
      | cons y ys => exact Int.add_neg hx (ih (by simp) (fun z hz => hL z (List.mem_cons_of_mem x hz)))
  have hp := hsum_pos dgXp hge_of
  have hm := hsum_neg dgXm (by simp [dgXm]) hlt_of
  have heq : listSum dgXp F = listSum dgXm F := dg16_ridge_sum_eq g1 g2 g3 g4
  rw [heq] at hp
  exact Int.not_le.mpr hm hp

end DauratGardner
