import RingCount.Interior
import Polygon

noncomputable section
open Real Set Filter Polygon Finset
open scoped Topology
namespace RingCount

variable {n : ℕ}

lemma away (n j : ℕ) (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) (hne : r ≠ 1) :
    0 < D n θ r j := by
  unfold D c
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne),
    mul_nonneg hr (sub_nonneg.mpr (cos_le_one (θ-angle n j)))]

lemma smooth {θ r : ℝ} (h : ∀ j ∈ range n, 0 < D n θ r j) :
    ContDiffAt ℝ 1 (radial n θ) r := by
  unfold radial
  apply ContDiffAt.sum
  intro j hj
  have hd : ContDiffAt ℝ 1 (fun x => D n θ x j) r := by
    unfold D
    exact (contDiffAt_const.add (contDiffAt_id.pow 2)).sub ((contDiffAt_const.mul contDiffAt_id).mul contDiffAt_const)
  exact (contDiffAt_const.sub contDiffAt_id).div (hd.mul (hd.sqrt (h j hj).ne'))
    (mul_pos (h j hj) (sqrt_pos.mpr (h j hj))).ne'

lemma center (hn : 3 ≤ n) (θ : ℝ) :
    radial n θ 0 = 0 ∧ ContDiffAt ℝ 1 (radial n θ) 0 ∧ 0 < deriv (radial n θ) 0 := by
  refine ⟨by simpa [radial,D] using sum_cos hn θ,smooth (by simp [D]),?_⟩
  rw [(radial_deriv_zero (sum_cos_sq hn θ)).deriv]
  positivity

def cut (n : ℕ) (r : ℝ) := ∑ j ∈ range n,
  if c n 0 j = 1 then (1 : ℝ) else
    (1-r)^2 * ((c n 0 j-r) / (D n 0 r j * √(D n 0 r j)))

lemma cut_cont (n : ℕ) : ContinuousOn (cut n) (Icc 0 1) := by
  unfold cut
  apply continuousOn_finset_sum
  intro j _
  by_cases e : c n 0 j = 1
  · simp only [e,if_true]; exact continuousOn_const
  simp only [if_neg e]
  have hd : Continuous (fun r => D n 0 r j) := by unfold D; fun_prop
  apply ContinuousOn.mul (by fun_prop)
  refine ContinuousOn.div (by fun_prop) (hd.mul hd.sqrt).continuousOn ?_
  intro r hr
  have hp : 0 < D n 0 r j := by
    by_cases he : r = 1
    · have h : c n 0 j < 1 := lt_of_le_of_ne (cos_le_one _) e
      rw [he,D]; linarith
    exact away n j 0 hr.1 he
  exact (mul_pos hp (sqrt_pos.mpr hp)).ne'

lemma cut_end (hn : 3 ≤ n) : 0 < cut n 1 := by
  unfold cut
  apply Finset.sum_pos'
  · intro j _
    split <;> simp
  · exact ⟨0,mem_range.mpr (by omega),by simp [c,angle]⟩

lemma cut_eq (n : ℕ) {r : ℝ} (hr : r < 1) :
    cut n r = (1-r)^2 * radial n 0 r := by
  unfold cut radial
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split
  · rename_i e
    have d : D n 0 r j = (1-r)^2 := by rw [D,e]; ring
    rw [d,e,sqrt_sq (sub_nonneg.mpr hr.le)]
    have h := sub_pos.mpr hr
    field_simp
  · rfl

lemma A_inner (hn : 3 ≤ n) :
    ∀ᶠ m : ℝ in atTop, ∃ x ∈ Ioo (0:ℝ) 1,
      ∀ r ∈ Ioo (0:ℝ) 1, eqn m (radial n 0) r ↔ r = x := by
  obtain ⟨e,cg,d⟩ := center hn 0
  refine inside_one e cg d (cut_cont n) ?_ (cut_end hn)
  intro r hr
  rw [cut_eq n hr.2]
  have h := vertex_pos hn hr.1 hr.2
  exact ⟨mul_pos (sq_pos_of_pos (sub_pos.mpr hr.2)) h,
    mul_le_of_le_one_left h.le (by nlinarith [hr.1,hr.2])⟩

lemma slope (hn : 3 ≤ n) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hz : radial n (π/n) p = 0) : deriv (radial n (π/n)) p < 0 := by
  let a := -log p
  have ha : 0 < a := neg_pos.mpr (log_neg hp hp1)
  have ea : exp (-a) = p := by simp [a,exp_log hp]
  have wa : W n a = 0 := by rw [W_radial ha,ea,hz,mul_zero]
  have neg : deriv (W n) a < 0 := by
    obtain ⟨e,cg,hd⟩ := center hn (π/n)
    obtain ⟨d,⟨hd0,hdp⟩,pos,_⟩ := start e cg hd hp
    let b := -log d
    have hab : a < b := neg_lt_neg (log_lt_log hd0 hdp)
    have eb : exp (-b) = d := by simp [b,exp_log hd0]
    have wb : W n b < 0 := by
      rw [W_radial (ha.trans hab),eb]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) pos
    have diff : DifferentiableOn ℝ (W n) (Ioi 0) :=
      fun _ ht => (W_link n ht).differentiableAt.differentiableWithinAt
    obtain ⟨t,ht,et⟩ := exists_deriv_eq_slope (W n) hab
      (diff.continuousOn.mono (fun _ h => ha.trans_le h.1))
      (diff.mono (fun _ h => ha.trans h.1))
    by_contra! no
    have he := W_sign hn a t ha ht.1 no
    rw [et,wa,sub_zero] at he
    exact (not_lt_of_ge he.le) (div_neg_of_neg_of_pos wb (sub_pos.mpr hab))
  have de := (hasDerivAt_id' a).neg.exp
  have dg := ((smooth (n := n) (θ := π/n) (r := exp (-a))
    (fun j _ => away n j _ (exp_pos _).le (by rw [ea]; exact hp1.ne))).differentiableAt
    le_rfl).hasDerivAt
  have dw := (((de.pow 2).const_mul (√2)).neg.mul (dg.comp a de))
  have hw : W n =ᶠ[𝓝 a] (fun u => -(√2 * exp (-u)^2) * radial n (π/n) (exp (-u))) := by
    filter_upwards [lt_mem_nhds ha] with u hu using W_radial hu
  rw [(dw.congr_of_eventuallyEq hw).deriv] at neg
  simp only [Function.comp_apply, ea, hz, mul_zero, zero_add] at neg
  apply lt_of_not_ge
  intro h
  exact (not_le_of_gt neg) (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity))
    (mul_nonpos_of_nonneg_of_nonpos h (by nlinarith)))

lemma B_inner (hn : 3 ≤ n) :
    ∀ᶠ m : ℝ in atTop, ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < 1 ∧
      ∀ r ∈ Ioo (0:ℝ) 1, eqn m (radial n (π/n)) r ↔ r = x ∨ r = y := by
  obtain ⟨p,hp,hpa,hz,hu⟩ := one_radius hn
  have hp1 := hpa.trans_le (cos_le_one _)
  obtain ⟨e,cg,d⟩ := center hn (π/n)
  have lt (j : ℕ) (hj : j ∈ range n) : c n (π/n) j < 1 := by
    have hn' : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
    have l : 0 < π / n := by positivity
    have u := div_lt_div_of_pos_left pi_pos (by norm_num : (0:ℝ) < 2) hn'
    exact (mid_cos_le hn (mem_range.mp hj)).trans_lt
      (by simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0) u.le l)
  have hd (j : ℕ) (hj : j ∈ range n) : 0 < D n (π/n) 1 j := by
    rw [D]; linarith [lt j hj]
  refine inside_two e cg d hp hp1 hz (smooth (fun j _ => away n j _ hp.le hp1.ne))
    (slope hn hp hp1 hz) hu ?_ ?_
  · intro r hr
    rcases hr.2.eq_or_lt with he|hl
    · rw [he]; exact (smooth hd).continuousAt.continuousWithinAt
    exact (smooth (fun j _ => away n j _ hr.1 hl.ne)).continuousAt.continuousWithinAt
  · exact Finset.sum_neg (fun j hj => div_neg_of_neg_of_pos (sub_neg.mpr (lt j hj))
      (mul_pos (hd j hj) (sqrt_pos.mpr (hd j hj)))) ⟨0,mem_range.mpr (by omega)⟩

end RingCount
