import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Std.Tactic.BVDecide

theorem arctan_pos_tail {x : ℝ} (hx : 0 < x) :
    |Real.arctan x - Real.pi / 2| ≤ 1 / x := by
  rw [abs_of_neg (sub_neg.mpr (Real.arctan_lt_pi_div_two x)), neg_sub,
    ← Real.arctan_inv_of_pos hx, one_div]
  exact Real.arctan_le_self (inv_nonneg.mpr hx.le)

theorem arctan_neg_tail {x : ℝ} (hx : x < 0) :
    |Real.arctan x + Real.pi / 2| ≤ 1 / (-x) := by
  simpa only [Real.arctan_neg, neg_sub_left, abs_neg, add_comm] using arctan_pos_tail (neg_pos.mpr hx)

theorem tanh_pos_tail {x : ℝ} (_hx : 0 < x) :
    |Real.tanh x - 1| ≤ 2 * Real.exp (-2 * x) := by
  have h := Real.exp_pos x
  have hp := Real.exp_pos (-x)
  rw [abs_of_neg (sub_neg.mpr (Real.tanh_lt_one x)), neg_sub, Real.tanh_eq,
    show (-2 : ℝ) * x = -x + -x by ring, Real.exp_add]
  apply (le_of_sub_nonneg _)
  field_simp [show Real.exp x + Real.exp (-x) ≠ 0 by positivity]
  have prod : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_nonneg hp.le (sq_nonneg (Real.exp (-x))),
    congrArg (fun t : ℝ => t * Real.exp (-x)) prod]

theorem tanh_neg_tail {x : ℝ} (hx : x < 0) :
    |Real.tanh x + 1| ≤ 2 * Real.exp (2 * x) := by
  simpa only [Real.tanh_neg, neg_sub_left, abs_neg, neg_mul_neg, add_comm] using
    tanh_pos_tail (neg_pos.mpr hx)

-- A rational lower bound for e raised to a natural power gives a certificate
-- for any numerical tail threshold, using only exact rational arithmetic.
theorem tanh_pos_tail_of_pow {x ε : ℝ} (n : ℕ) (hx : 0 < x)
    (hn : (n : ℝ) ≤ 2*x) (hε : 0 ≤ ε) (h : 2 ≤ ε * (2.7 : ℝ)^n) :
    |Real.tanh x - 1| ≤ ε := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2.7 : ℝ)^n ≤ Real.exp (2*x) := calc
    _ ≤ (Real.exp 1)^n := pow_le_pow_left₀ (by norm_num) he _
    _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ _ := Real.exp_le_exp.mpr hn
  apply (tanh_pos_tail hx).trans
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_left hpow hε)

theorem tanh_neg_tail_of_pow {x ε : ℝ} (n : ℕ) (hx : x < 0)
    (hn : (n : ℝ) ≤ 2*(-x)) (hε : 0 ≤ ε) (h : 2 ≤ ε * (2.7 : ℝ)^n) :
    |Real.tanh x + 1| ≤ ε := by
  simpa only [Real.tanh_neg, neg_sub_left, abs_neg, add_comm] using
    tanh_pos_tail_of_pow n (neg_pos.mpr hx) hn hε h

theorem exp_scaling_identity (k : ℤ) (p r : ℝ) :
    Real.exp ((k : ℝ) * Real.log 2 + p + r) = (2 : ℝ)^k * Real.exp p * Real.exp r := by
  rw [Real.exp_add, Real.exp_add, ← Real.rpow_intCast,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]

theorem log_scaling_identity (k : ℤ) {m : ℝ} (hm : 0 < m) :
    Real.log ((2 : ℝ)^k * m) = (k : ℝ) * Real.log 2 + Real.log m := by
  rw [Real.log_mul (by positivity) hm.ne', Real.log_zpow]

theorem rel_error_compose (a b e f : ℝ) (ha : |a| ≤ e) (hb : |b| ≤ f) :
    |(1+a)*(1+b)-1| ≤ e + f + e*f := by
  rw [show (1+a)*(1+b)-1 = (a+b)+a*b by ring]
  calc
    _ ≤ |a+b| + |a*b| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add ((abs_add_le ..).trans (add_le_add ha hb))
        (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))

theorem odd_symmetry_transfer {a b ε : ℝ} (h : |a-b| ≤ ε) : |(-a)-(-b)| ≤ ε := by
  rwa [show -a - -b = -(a-b) by ring, abs_neg]

theorem even_symmetry_transfer {f g : ℝ → ℝ} (hf : Function.Even f) (hg : Function.Even g)
    {x ε : ℝ} (h : |f x-g x| ≤ ε) : |f (-x)-g (-x)| ≤ ε := by
  rwa [hf, hg]

-- Sufficient reciprocal-multiply conditions for every n in [0,b].
-- Splitting n into quotient and remainder avoids an exponential division circuit.
theorem reciprocal_mul_div {n m s d : ℕ} (b : ℕ) (hn : n ≤ b) (hd : 0 < d)
    (hlo : s ≤ d*m) (hhi : b/d * (d*m-s) + (d-1)*m < s) : n*m/s = n/d := by
  let q := n/d
  let r := n%d
  let e := d*m-s
  have parts : d*q+r = n := Nat.div_add_mod n d
  have err : s+e = d*m := Nat.add_sub_of_le hlo
  have hq : q ≤ b/d := Nat.div_le_div_right hn
  have hr : r ≤ d-1 := Nat.le_pred_of_lt (Nat.mod_lt n hd)
  have bound : q*e + r*m < s :=
    lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right e hq) (Nat.mul_le_mul_right m hr)) hhi
  have prod : n*m = q*s + (q*e + r*m) := calc
    _ = (d*q+r)*m := congrArg (· * m) parts.symm
    _ = q*(d*m) + r*m := by ring
    _ = _ := by rw [← err]; ring
  apply Nat.div_eq_of_lt_le
  · change q*s ≤ n*m
    rw [prod]
    omega
  · change n*m < (q+1)*s
    rw [prod, Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left bound _

theorem u32_mul_shift_div (x : BitVec 32) (m s d : ℕ) (hm : m < 2^32)
    (hs : s < 2^32) (hd : 0 < d) (hd' : d < 2^32) (hlo : 2^s ≤ d*m)
    (hhi : (2^32-1)/d * (d*m-2^s) + (d-1)*m < 2^s) :
    (((x.setWidth 64 * BitVec.ofNat 64 m) >>> BitVec.ofNat 32 s).setWidth 32) =
      x / BitVec.ofNat 32 d := by
  have lim := x.isLt
  have prod : x.toNat*m < 2^64 := by
    have h := Nat.mul_le_mul (Nat.le_pred_of_lt lim) (Nat.le_pred_of_lt hm)
    exact lt_of_le_of_lt h (by decide)
  have quotient := reciprocal_mul_div (2^32-1) (Nat.le_pred_of_lt lim) hd hlo hhi
  have fit : x.toNat/d < 2^32 := lt_of_le_of_lt (Nat.div_le_self ..) lim
  apply BitVec.eq_of_toNat_eq
  simp [bitvec_to_nat, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  norm_num at prod hs hd' fit
  rw [Nat.mod_eq_of_lt prod, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hd', quotient, Nat.mod_eq_of_lt fit]
