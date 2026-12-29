import RingCount.Count

noncomputable section
open Real Polygon Finset Set Filter
open scoped Topology
namespace RingCount

variable {n : ℕ} {u x : ℝ}

def moment (n : ℕ) (θ x : ℝ) := ∑ j ∈ range n, 1 / (x - c n θ j)^2

lemma resolvent_d (n : ℕ) (θ : ℝ) (hu : 0 < u) :
    HasDerivAt (fun t => g n θ (cosh t)) (-sinh u * moment n θ (cosh u)) u := by
  unfold g moment
  rw [Finset.mul_sum]
  apply HasDerivAt.sum
  intro j _
  have ne := (sub_pos.mpr ((cos_le_one (θ-angle n j)).trans_lt
    (one_lt_cosh.mpr hu.ne'))).ne'
  convert (hasDerivAt_const u (1:ℝ)).div ((hasDerivAt_cosh u).sub_const (c n θ j)) ne using 1
  ring

lemma two_nearest (hn : 3 ≤ n) (hx : 1 < x) :
    2 ≤ (x - apothem n) * g n (π/n) x ∧
    2 ≤ (x - apothem n)^2 * moment n (π/n) x := by
  have h : ({0,1} : Finset ℕ) ⊆ range n := by
    intro j hj
    simp at hj
    rw [Finset.mem_range]
    omega
  have hc : c n (π/n) 1 = apothem n := by
    rw [c,angle,Nat.cast_one,mul_one,show π/n-2*π/n = -(π/n) by ring,cos_neg]
    rfl
  have h0 : c n (π/n) 0 = apothem n := by simp [c,angle,apothem]
  have hd : 0 < x-apothem n := sub_pos.mpr ((cos_le_one _).trans_lt hx)
  have he (j : ℕ) : 0 < x-c n (π/n) j := sub_pos.mpr ((cos_le_one _).trans_lt hx)
  unfold g moment
  rw [Finset.mul_sum,Finset.mul_sum]
  constructor
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun j _ _ => mul_nonneg hd.le
      (one_div_nonneg.mpr (he j).le)))
    simp [hc,h0,hd.ne',← mul_div_assoc]
    norm_num
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun j _ _ => mul_nonneg (sq_nonneg _)
      (one_div_nonneg.mpr (sq_nonneg _))))
    simp [hc,h0,hd.ne',← mul_div_assoc]
    norm_num

lemma denom_d (hn : 3 ≤ n) (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => 1+cosh (n*v))
      ((1+cosh (n*u))*sinh u*g n (π/n) (cosh u)) u := by
  have hs := sinh_pos_iff.mpr hu
  convert (((hasDerivAt_id' u).const_mul (n:ℝ)).cosh.const_add 1) using 1
  rw [g_mid hn u hu,tanh_eq_sinh_div_cosh]
  have e : n*u = 2*((n:ℝ)*u/2) := by ring
  have ch : 1+cosh (n*u) = 2*cosh (n*u/2)^2 := by
    conv_lhs => rw [e,cosh_two_mul,sinh_sq]
    ring
  rw [ch,show sinh (n*u)=2*sinh (n*u/2)*cosh (n*u/2) by
    conv_lhs => rw [e,sinh_two_mul]]
  have h := cosh_pos (n*u/2)
  field_simp
  ring

private lemma product_bound {d G S : ℝ} (hd : 0 < d) (hg : 2 ≤ d * G)
    (hs : 2 ≤ d^2*S) : 3*G ≤ d*(S+G*G) := by
  apply le_of_mul_le_mul_left _ hd
  nlinarith [mul_nonneg (show 0 ≤ d*G-2 by linarith) (show 0 ≤ d*G-1 by linarith)]

def envelope (n : ℕ) (u : ℝ) :=
  (cosh u - apothem n)^3 * g n (π/n) (cosh u) / (1+cosh (n*u))

lemma envelope_decr (hn : 3 ≤ n) : AntitoneOn (envelope n) (Ioi 0) := by
  have diff (v : ℝ) (hv : 0 < v) :=
    ((((hasDerivAt_cosh v).sub_const (apothem n)).pow 3).mul
      (resolvent_d n (π/n) hv)).div (denom_d hn hv)
      (show 1 + cosh (n*v) ≠ 0 by positivity)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun v hv => (diff v hv).continuousAt.continuousWithinAt)
    (fun v hv => (diff v (interior_subset hv)).differentiableAt.differentiableWithinAt)
  intro v hv
  have hv' : 0 < v := interior_subset hv
  have hx := one_lt_cosh.mpr hv'.ne'
  have hd : 0 < cosh v-apothem n := sub_pos.mpr ((cos_le_one _).trans_lt hx)
  obtain ⟨a,b⟩ := two_nearest hn hx
  have d := product_bound hd a b
  rw [(diff v hv').deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have hs := sinh_pos_iff.mpr hv'
  push_cast
  norm_num
  linear_combination (cosh v-apothem n)^2 * sinh v * (1+cosh (n*v)) * d

lemma weighted_A (hn : 3 ≤ n) :
    AntitoneOn (fun v : ℝ => (cosh v-apothem n)^3 * Polygon.A n v) (Ioi 0) := by
  have e (v : ℝ) (hv : 0 < v) :
      (cosh v-apothem n)^3 * Polygon.A n v = n * envelope n v := by
    rw [envelope,g_mid hn v hv,Polygon.A,div_mul_eq_div_div]
    ring
  intro v hv w hw l
  dsimp only
  rw [e v hv,e w hw]
  exact mul_le_mul_of_nonneg_left (envelope_decr hn hv hw l) (Nat.cast_nonneg _)

lemma as_cosh (hx : 1 < x) : ∃ u : ℝ, 0 < u ∧ cosh u = x := by
  let s := √(x^2-1)
  have l : 0 < x^2-1 := by nlinarith
  refine ⟨arsinh s,arsinh_pos_iff.mpr (sqrt_pos.mpr l),?_⟩
  rw [cosh_arsinh,show s^2 = x^2-1 from sq_sqrt l.le,add_sub_cancel,sqrt_sq (by linarith)]

lemma ratio_inc {v : ℝ} (hn : 3 ≤ n) (hu : 0 < u) (h : u < v) : R n u < R n v := by
  have h2 : 2 < (n:ℝ) := by exact_mod_cast (show 2 < n by omega)
  have hp : 0 < sinh (n*u/2) := sinh_pos_iff.mpr (by positivity)
  exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg
    (coth_incr h2 hu (hu.trans h) h) (ratio_strictMonoOn h2 hu (hu.trans h) h).le
    (ratio_pos h2 hu) (by have hv := hu.trans h; positivity)

lemma weighted_step {y : ℝ} (hn : 3 ≤ n) (hx : 1 < x) (h : x < y)
    (hy : Q n (π/n) y ≤ 0) :
    (x-apothem n)^3*Q n (π/n) x < (y-apothem n)^3*Q n (π/n) y := by
  obtain ⟨u,hu,rfl⟩ := as_cosh hx
  obtain ⟨v,hv,rfl⟩ := as_cosh (hx.trans h)
  have uv : u < v := by
    by_contra! no
    exact (not_le_of_gt h) (cosh_strictMonoOn.monotoneOn hv.le hu.le no)
  have pos (t : ℝ) (ht : 0 < t) : 0 < Polygon.A n t := by
    unfold Polygon.A
    rw [tanh_eq_sinh_div_cosh]
    positivity
  have nn : 0 < (n:ℝ) := by positivity
  rw [Q_formula hn (g_mid hn) hv] at hy
  have neg := nonpos_of_mul_nonpos_right hy (mul_pos nn (pos v hv))
  have dw : 0 < cosh u-apothem n := sub_pos.mpr ((cos_le_one _).trans_lt hx)
  rw [Q_formula hn (g_mid hn) hu,Q_formula hn (g_mid hn) hv]
  have a := mul_lt_mul_of_pos_left (sub_lt_sub_right (ratio_inc hn hu uv) 1)
    (mul_pos (pow_pos dw 3) (pos u hu))
  have b := mul_le_mul_of_nonpos_right (weighted_A hn hu hv uv.le) neg
  convert mul_lt_mul_of_pos_left (a.trans_le b) nn using 1 <;> ring

end RingCount
