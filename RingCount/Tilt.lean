import RingCount.Transfer
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

noncomputable section
open Real Polygon Set Filter
open scoped Topology
namespace RingCount

variable {n : ℕ} {u v C : ℝ}

def tilt (n : ℕ) (C u : ℝ) := W n u + C * (1 - exp (-u)^3)
def spanD (n : ℕ) (u : ℝ) := exp (-u) * (cosh u-apothem n)
def offset (n : ℕ) (C u : ℝ) := 8*C*(spanD n u)^2*√(spanD n u)

lemma spanD_pos (n : ℕ) (hu : 0 < u) : 0 < spanD n u :=
  mul_pos (exp_pos _) (sub_pos.mpr ((cos_le_one _).trans_lt (one_lt_cosh.mpr hu.ne')))

lemma offset_mono (hC : 0 < C) (hu : 0 < u) (ha : exp (-u) < apothem n) (h : u < v) :
    offset n C u ≤ offset n C v := by
  have id (w : ℝ) : spanD n w = (1 + exp (-w)^2 - 2*apothem n*exp (-w))/2 := by
    rw [spanD,cosh_eq,exp_neg]
    field_simp
    ring
  have e : exp (-v) < exp (-u) := exp_lt_exp.mpr (neg_lt_neg h)
  have l : spanD n u ≤ spanD n v := by
    rw [id,id]
    nlinarith
  have p := spanD_pos n hu
  unfold offset
  gcongr

lemma offset_eval (n : ℕ) (C : ℝ) (hu : 0 < u) :
    exp (-(u/2)) / π * (offset n C u *
      (3*π/(8*(cosh u-apothem n)^2*√(cosh u-apothem n)))) =
      3*C*exp (-u)^3 := by
  have hd : 0 < cosh u-apothem n :=
    sub_pos.mpr ((cos_le_one _).trans_lt (one_lt_cosh.mpr hu.ne'))
  have hs := sqrt_pos.mpr hd
  have he : exp (-(u/2)) = √(exp (-u)) := by rw [← neg_div,exp_half]
  rw [offset,spanD,he,sqrt_mul (exp_pos _).le]
  have h := Real.pi_pos
  field_simp
  linear_combination 24*C*exp (-u)^2*(cosh u-apothem n)^2*√(cosh u-apothem n)*π * (sq_sqrt (exp_pos (-u)).le)

lemma tilt_d (n : ℕ) (C : ℝ) (hu : 0 < u) :
    HasDerivAt (tilt n C)
      (exp (-(u/2))/π * transform (shifted n (offset n C u)) (cosh u)) u := by
  have d := (W_link n hu).add ((((hasDerivAt_id' u).neg.exp.pow 3).const_sub 1).const_mul C)
  rw [(shift_eval n (offset n C u) (one_lt_cosh.mpr hu.ne')).2,mul_add,offset_eval n C hu]
  unfold transform
  convert d using 1
  norm_num
  ring

lemma tilt_step (hn : 3 ≤ n) (hC : 0 < C) (hu : 0 < u) (ha : exp (-u) < apothem n)
    (h : u < v) (d : 0 ≤ deriv (tilt n C) u) : 0 < deriv (tilt n C) v := by
  have hv := hu.trans h
  have hx := one_lt_cosh.mpr hu.ne'
  have hy := one_lt_cosh.mpr hv.ne'
  rw [(tilt_d n C hu).deriv] at d
  rw [(tilt_d n C hv).deriv]
  apply mul_pos (by positivity)
  have hb : 0 ≤ offset n C u := by unfold offset; positivity
  have p := shift_propagates hn hb hx (cosh_strictMonoOn hu.le hv.le h)
    (nonneg_of_mul_nonneg_right d (by positivity))
  apply p.trans_le
  rw [(shift_eval n _ hy).2,(shift_eval n _ hy).2]
  have hd : 0 < cosh v-apothem n := sub_pos.mpr ((cos_le_one _).trans_lt hy)
  gcongr
  exact offset_mono hC hu ha h

lemma no_three_tilt {w : ℝ} (hn : 3 ≤ n) (hC : 0 < C) (hu : 0 < u)
    (ha : exp (-u) < apothem n) (h : u < v) (h' : v < w)
    (eu : tilt n C u = 0) (ev : tilt n C v = 0) (ew : tilt n C w = 0) : False := by
  have cont : ContinuousOn (tilt n C) (Ioi 0) :=
    fun _ hx => (tilt_d n C hx).continuousAt.continuousWithinAt
  obtain ⟨p,hp,dp⟩ := exists_deriv_eq_zero h (cont.mono (fun _ hx => hu.trans_le hx.1))
    (eu.trans ev.symm)
  obtain ⟨q,hq,dq⟩ := exists_deriv_eq_zero h' (cont.mono (fun _ hx => (hu.trans h).trans_le hx.1))
    (ev.trans ew.symm)
  have l := (exp_lt_exp.mpr (neg_lt_neg hp.1)).trans ha
  exact (tilt_step hn hC (hu.trans hp.1) l (hp.2.trans hq.1) dp.ge).ne dq.symm

lemma tilt_root {t r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (e : H (radial n (π/n)) r = t) : tilt n (√2*t) (-log r) = 0 := by
  have hu := neg_pos.mpr (log_neg hr hr1)
  rw [tilt,W_radial hu,neg_neg,exp_log hr]
  have he := (div_eq_iff (sub_pos.mpr (cube_lt hr1)).ne').mp e
  linear_combination -√2 * he

lemma no_three_H {x y z t : ℝ} (hn : 3 ≤ n) (ht : 0 < t) (hx : 0 < x)
    (xy : x < y) (yz : y < z) (za : z < apothem n)
    (ex : H (radial n (π/n)) x = t) (ey : H (radial n (π/n)) y = t)
    (ez : H (radial n (π/n)) z = t) : False := by
  have hy := hx.trans xy
  have hz := hy.trans yz
  have z1 := za.trans_le (cos_le_one _)
  exact no_three_tilt hn (show 0 < √2*t by positivity) (neg_pos.mpr (log_neg hz z1))
    (by rw [neg_neg,exp_log hz]; exact za)
    (neg_lt_neg (log_lt_log hy yz)) (neg_lt_neg (log_lt_log hx xy))
    (tilt_root hz z1 ez) (tilt_root hy (yz.trans z1) ey)
    (tilt_root hx (xy.trans (yz.trans z1)) ex)

end RingCount
