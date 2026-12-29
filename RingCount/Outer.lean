import RingCount.Rays

noncomputable section
open Real Set Filter Polygon Finset
namespace RingCount

def J (n : ℕ) (θ r : ℝ) := r^2 * (-radial n θ r) / (r^3-1)

lemma big_cube {r : ℝ} (hr : 1 < r) : 0 < r^3-1 := by
  have h := mul_pos (sub_pos.mpr hr) (show 0 < r^2+r+1 by nlinarith)
  linarith

lemma eqn_J {n : ℕ} {θ r m : ℝ} (hm : 0 < m) (hr : 1 < r) :
    eqn m (radial n θ) r ↔ J n θ r = 1 / m := by
  rw [eqn,J,div_eq_div_iff (big_cube hr).ne' hm.ne']
  constructor <;> intro h <;> linarith

private lemma ratio {x y a : ℝ} (hx : 1 < x) (h : x < y) (ha : 0 < a) :
    y / (y^2+a*y+1) < x / (x^2+a*x+1) := by
  have x0 : 0 < x := by linarith
  have y0 := x0.trans h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_pos (sub_pos.mpr h) (show 0 < x*y-1 by nlinarith)
  linarith

private def part (c r : ℝ) := r^2 * ((r-c) / ((1+r^2-2*r*c)*√(1+r^2-2*r*c))) / (r^3-1)
private def normD (c r : ℝ) := (1+r^2-2*r*c)/(r+1)^2
private def weight (c r : ℝ) :=
  ((r-c)/(r-1)) * (r/(r+1)^2) * (r/(r^2+r+1)) * (1/(r+1)) *
    (1/(normD c r * √(normD c r)))

private lemma factor {c r : ℝ} (hr : 1 < r) (hc : c ≤ 1) : part c r = weight c r := by
  have h1 : 0 < r+1 := by linarith
  have h2 : 0 < r-1 := by linarith
  have h3 : 0 < r^2+r+1 := by nlinarith
  have d : 0 < 1+r^2-2*r*c := by nlinarith [sq_pos_of_pos h2]
  unfold part weight normD
  rw [sqrt_div d.le,sqrt_sq h1.le,show r^3-1=(r-1)*(r^2+r+1) by ring]
  have sd := (sqrt_pos.mpr d).ne'
  field_simp
  ring

private lemma part_dec {c x y : ℝ} (hx : 1 < x) (h : x < y) (hc : c ≤ 1) (hl : -1 ≤ c) :
    part c y < part c x := by
  have hy := hx.trans h
  have x0 : 0 < x := by linarith
  have y0 := x0.trans h
  have a : (y-c)/(y-1) ≤ (x-c)/(x-1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have b : y/(y+1)^2 < x/(x+1)^2 := by
    rw [show (y+1)^2 = y^2+2*y+1 by ring,show (x+1)^2=x^2+2*x+1 by ring]
    exact ratio hx h (by norm_num)
  have e : y/(y^2+y+1) < x/(x^2+x+1) := by simpa using ratio hx h zero_lt_one
  have nd : normD c x ≤ normD c y := by
    have id (r : ℝ) (hr : 0 < r) : normD c r = 1-2*(1+c)*(r/(r+1)^2) := by
      unfold normD
      field_simp
      ring
    rw [id x x0,id y y0]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left b.le (by linarith)) _
  have dx : 0 < normD c x := div_pos (by nlinarith [sq_pos_of_pos (sub_pos.mpr hx)]) (by positivity)
  have dy := dx.trans_le nd
  have d : 1/(normD c y * √(normD c y)) ≤ 1/(normD c x * √(normD c x)) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul nd (sqrt_le_sqrt nd) (sqrt_nonneg _) dy.le)
  have f : 1/(y+1) < 1/(x+1) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have ay : 0 < (y-c)/(y-1) := div_pos (by linarith) (by linarith)
  have ax := ay.trans_le a
  rw [factor hy hc,factor hx hc]
  unfold weight
  have p := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos a b (by positivity) ax
  exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg
    (mul_lt_mul_of_lt_of_le_of_pos_of_nonneg
      (mul_lt_mul_of_lt_of_le_of_pos_of_nonneg p e.le (by positivity) (by positivity))
        f.le (by positivity) (by positivity)) d (by positivity) (by positivity)

lemma J_dec {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) : StrictAntiOn (J n θ) (Ioi 1) := by
  have id (r : ℝ) : J n θ r = ∑ j ∈ range n, part (c n θ j) r := by
    unfold J radial
    rw [← Finset.sum_neg_distrib, Finset.mul_sum,Finset.sum_div]
    simp only [part, D, ← neg_div,neg_sub]
  intro x hx y _ h
  rw [id,id]
  exact Finset.sum_lt_sum_of_nonempty ⟨0,mem_range.mpr (by omega)⟩
    (fun j _ => part_dec hx h (cos_le_one _) (neg_one_le_cos _))

private lemma lower {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) {r : ℝ} (hr : 1 < r) (hr2 : r ≤ 2) :
    (n:ℝ) / 27 ≤ -radial n θ r := by
  have h0 : 0 < r := by linarith
  calc
    _ ≤ (n:ℝ)*r / 27 := by gcongr; exact le_mul_of_one_le_right (by positivity) hr.le
    _ = ∑ j ∈ range n, (r - c n θ j)/27 := by
      rw [← Finset.sum_div,Finset.sum_sub_distrib,sum_cos hn θ]
      simp
    _ ≤ -radial n θ r := by
      unfold radial
      rw [← Finset.sum_neg_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [← neg_div,neg_sub]
      have dp := away n j θ h0.le hr.ne'
      have du : D n θ r j ≤ 9 := by
        unfold D c
        nlinarith [neg_one_le_cos (θ-angle n j)]
      have su : √(D n θ r j) ≤ 3 := by
        nlinarith [sq_sqrt dp.le]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr ((cos_le_one _).trans hr.le))
        (by positivity) (by nlinarith [sqrt_nonneg (D n θ r j)])

private lemma upper (n : ℕ) (θ : ℝ) {r : ℝ} (hr : 2 ≤ r) :
    -radial n θ r ≤ (n:ℝ) := by
  have id : (n:ℝ) = ∑ _j ∈ range n, (1:ℝ) := by simp
  unfold radial
  rw [← Finset.sum_neg_distrib,id]
  refine sum_le_sum fun j _ => ?_
  rw [← neg_div,neg_sub]
  have u : c n θ j ≤ 1 := cos_le_one _
  have hD : r - c n θ j ≤ D n θ r j := by
    unfold D
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr u)]
  have hp : 0 < D n θ r j := by linarith
  have hs : 1 ≤ √(D n θ r j) := by nlinarith [sq_sqrt hp.le,sqrt_nonneg (D n θ r j)]
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)

theorem exterior {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ z : ℝ, 1 < z ∧ ∀ r : ℝ, 1 < r → (eqn m (radial n θ) r ↔ r = z) := by
  have hn0 : 0 < (n:ℝ) := by positivity
  let u := 1 + min 1 (m*n/200)
  let v := 3 + m*n
  have hu : 1 < u := lt_add_of_pos_right _ (by positivity)
  have hu2 : u ≤ 2 := by unfold u; linarith [min_le_left (1:ℝ) (m*n/200)]
  have hv : 2 < v := by unfold v; linarith [mul_pos hm hn0]
  have huv := hu2.trans_lt hv
  have lu : 1/m < J n θ u := by
    rw [J,div_lt_div_iff₀ hm (big_cube hu)]
    have a : u-1 ≤ m*n/200 := by unfold u; linarith [min_le_right (1:ℝ) (m*n/200)]
    have b : u^3-1 ≤ 7*(u-1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.le)
        (show 0 ≤ 7-(u^2+u+1) by nlinarith)]
    have low := lower hn θ hu hu2
    have h : (n:ℝ)/27 ≤ u^2 * -radial n θ u :=
      low.trans (le_mul_of_one_le_left (by linarith) (by nlinarith))
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right h hm.le)
    rw [one_mul]
    calc
      _ ≤ 7 * (m*n/200) := b.trans (mul_le_mul_of_nonneg_left a (by norm_num))
      _ = (7/200:ℝ) * (m*n) := by ring
      _ < (1/27:ℝ) * (m*n) := mul_lt_mul_of_pos_right (by norm_num) (mul_pos hm hn0)
      _ = _ := by ring
  have uv : J n θ v < 1/m := by
    rw [J,div_lt_div_iff₀ (big_cube (by linarith : 1 < v)) hm]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (upper n θ hv.le) (sq_nonneg v)) hm.le
    have he : v^2*(n:ℝ)*m = v^2*(v-3) := by unfold v; ring
    linarith [show 1 < v^2 by nlinarith]
  have cont : ContinuousOn (J n θ) (Icc u v) := by
    intro r hr
    have l := hu.trans_le hr.1
    have cr := (smooth (n:=n) (θ:=θ) (r:=r)
      (fun j _ => away n j θ (by linarith) l.ne')).continuousAt
    exact (((continuousAt_id.pow 2).mul cr.neg).div
      ((continuousAt_id.pow 3).sub continuousAt_const) (big_cube l).ne').continuousWithinAt
  obtain ⟨z,hz,ez⟩ := intermediate_value_Ioo' huv.le cont
    (show 1/m ∈ Ioo (J n θ v) (J n θ u) from ⟨uv,lu⟩)
  have z1 := hu.trans hz.1
  refine ⟨z,z1,fun r hr => ?_⟩
  rw [eqn_J hm hr]
  exact ⟨fun e => (J_dec hn θ).injOn hr z1 (e.trans ez.symm), fun e => e.symm ▸ ez⟩

end RingCount
