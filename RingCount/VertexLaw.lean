import RingCount.MassKernel

noncomputable section
open Real Polygon Finset Set Filter
open scoped Topology
namespace RingCount

variable {n : ℕ} {x r m u : ℝ}

private lemma vertex_sum (hn : 3 ≤ n) (hx : 1 < x) :
    0 < ∑ j ∈ range n, (x*c n 0 j-1)/(x-c n 0 j)^2 := by
  obtain ⟨u,hu,rfl⟩ := as_cosh hx
  have hn' : 0 < (n:ℝ) := by positivity
  have hl : 0 < (n:ℝ)*u := by positivity
  have hd := sub_pos.mpr (one_lt_cosh.mpr hl.ne')
  have f := (hasDerivAt_sinh u).mul (resolvent_d n 0 hu)
  have i := (hasDerivAt_id' u).const_mul (n:ℝ)
  have d := (i.sinh.const_mul (n:ℝ)).div (i.cosh.sub_const 1) hd.ne'
  have e : (fun v => sinh v * g n 0 (cosh v)) =ᶠ[𝓝 u]
      fun v : ℝ => n*sinh (n*v)/(cosh (n*v)-1) := by
    filter_upwards [lt_mem_nhds hu] with v hv
    have hs := sinh_pos_iff.mpr hv
    rw [g_formula hn 0 v hv,mul_zero,cos_zero]
    rw [mul_div_assoc',mul_div_mul_left _ _ hs.ne']
  have he := f.unique (d.congr_of_eventuallyEq e)
  have neg : cosh u * g n 0 (cosh u) + sinh u * (-sinh u * moment n 0 (cosh u)) < 0 := by
    rw [he]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hd)
    have hl' : (n:ℝ)^2 * (1-cosh (n*u)) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos hn') (by linarith)
    linear_combination (n:ℝ)^2 * cosh_sq_sub_sinh_sq (n*u) + hl'
  refine lt_of_lt_of_eq (neg_pos.mpr neg) ?_
  unfold g moment
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have p : 0 < cosh u-c n 0 j := sub_pos.mpr ((cos_le_one _).trans_lt hx)
  have h : sinh u * (-sinh u * (1 / (cosh u - c n 0 j)^2)) =
      -(cosh u ^ 2 - 1) / (cosh u - c n 0 j)^2 := by
    rw [← sinh_sq]
    ring
  rw [h]
  field_simp
  ring

private lemma more_weight {c : ℝ} (hx : 1 < x) (hc : c ≤ 1) (hl : -1 ≤ c) :
    (x*c-1)/(x-c)^2 / √(x-1/x) ≤
      (x*c-1+(1-c^2)/4)/((x-c)^2*√(x-c)) := by
  have hx0 : 0 < x := by linarith
  have hp : 0 < x-1/x := sub_pos.mpr ((div_lt_iff₀ hx0).mpr (by nlinarith))
  have h : 0 < x-c := by linarith
  rw [div_mul_eq_div_div]
  refine le_trans ?_ (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (show x*c-1 ≤ x*c-1+(1-c^2)/4 by nlinarith) (sq_nonneg _)) (sqrt_nonneg _))
  rw [div_le_div_iff₀ (sqrt_pos.mpr hp) (sqrt_pos.mpr h)]
  rcases le_total (1/x) c with l|l
  · have hy := (div_le_iff₀ hx0).mp l
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith))
      (div_nonneg (by nlinarith) (sq_nonneg _))
  · have hy := (le_div_iff₀ hx0).mp l
    exact mul_le_mul_of_nonpos_left (sqrt_le_sqrt (by linarith))
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _))

private lemma vstrong (hn : 3 ≤ n) (hx : 1 < x) :
    0 < ∑ j ∈ range n, (x*c n 0 j-1+(1-(c n 0 j)^2)/4) /
      ((x-c n 0 j)^2*√(x-c n 0 j)) := by
  have p : 0 < x-1/x := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < x)).mpr (by nlinarith))
  have h := div_pos (vertex_sum hn hx) (sqrt_pos.mpr p)
  rw [Finset.sum_div] at h
  exact h.trans_le (Finset.sum_le_sum (fun j _ => more_weight hx (cos_le_one _) (neg_one_le_cos _)))

def fluxA (n : ℕ) (r : ℝ) := r^2*radial n 0 r

private lemma summand_d (c : ℝ) (hr : 0 < r) (hd : 0 < 1+r^2-2*r*c)
    (e : x = (1+r^2)/(2*r)) :
    HasDerivAt (fun z : ℝ => z^2*((c-z)/((1+z^2-2*z*c)*√(1+z^2-2*z*c))))
      (4*r^2*(x*c-1+(1-c^2)/4)/((1+r^2-2*r*c)^2*√(1+r^2-2*r*c))) r := by
  have h := hasDerivAt_id' r
  have l := ((h.pow 2).const_add 1).sub ((h.const_mul 2).mul_const c)
  let D := 1+r^2-2*r*c
  have hp : 0 < √D := sqrt_pos.mpr hd
  have d : HasDerivAt (fun z => (1+z^2-2*z*c)*√(1+z^2-2*z*c)) (3*(r-c)*√D) r := by
    convert l.mul (l.sqrt hd.ne') using 1
    norm_num
    change _ = _ * √D + D * (_ / (2 * √D))
    field_simp
    linear_combination (2*r-2*c) * (sq_sqrt hd.le)
  simp_rw [← mul_div_assoc]
  convert ((h.pow 2).mul (h.const_sub c)).div d (mul_pos hd hp).ne' using 1
  rw [e]
  norm_num
  have hd' : 0 < D := hd
  change 4*r^2*_ / (D^2*√D) = (_ * (D*√D) - _ * (3*(r-c)*√D)) / (D*√D)^2
  have aux (U V : ℝ) :
      (U * (D*√D) - V * (3*(r-c)*√D)) / (D*√D)^2 =
      (U*D - V*(3*(r-c))) / (D^2*√D) := by
    rw [mul_pow D]
    field_simp
    ring_nf
    rw [sq_sqrt hd'.le]
    ring
  rw [aux]
  congr 1
  unfold D
  field_simp
  ring

lemma fluxA_d (hn : 3 ≤ n) (hr : 0 < r) (hr1 : r < 1) :
    ∃ l : ℝ, 0 < l ∧ HasDerivAt (fluxA n) l r := by
  let x := (1+r^2)/(2*r)
  have hx : 1 < x := by
    unfold x
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
  have p := div_pos (vstrong hn hx) (sqrt_pos.mpr (show 0 < 2*r by positivity))
  refine ⟨_,p,?_⟩
  have id : fluxA n = fun z => ∑ j ∈ range n,
      z^2*((c n 0 j-z)/(D n 0 z j * √(D n 0 z j))) := by
    funext z; rw [fluxA,radial,Finset.mul_sum]
  rw [id,Finset.sum_div]
  apply HasDerivAt.sum
  intro j _
  have d := away n j 0 hr.le hr1.ne
  have e : D n 0 r j = 2*r*(x-c n 0 j) := by
    unfold D x
    field_simp
  have y : 0 < x - c n 0 j := sub_pos.mpr ((cos_le_one _).trans_lt hx)
  have a := sqrt_pos.mpr y
  have b := sqrt_pos.mpr (show 0 < 2*r by positivity)
  convert summand_d (c n 0 j) hr d (show x = _ from rfl) using 1
  change _ = 4*r^2*_ / ((D n 0 r j)^2 * √(D n 0 r j))
  rw [e,sqrt_mul (by positivity : 0 ≤ 2*r)]
  field_simp
  ring

lemma A_all (hn : 3 ≤ n) (hm : 0 < m) :
    ∃ x ∈ Ioo (0:ℝ) 1, ∀ r ∈ Ioo (0:ℝ) 1, eqn m (radial n 0) r ↔ r = x := by
  let f := fun t : ℝ => t^3 + m*fluxA n t
  have c : ContinuousOn f (Ico 0 1) := by
    exact (continuousOn_id.pow 3).add (continuousOn_const.mul
      ((continuousOn_id.pow 2).mul ((radial_cont n 0).mono
        (fun t ht => ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2⟩))))
  have strict : StrictMonoOn (fluxA n) (Ioo 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
    · intro t ht
      obtain ⟨_,_,h⟩ := fluxA_d hn ht.1 ht.2
      exact h.continuousAt.continuousWithinAt
    · intro t ht
      have l : t ∈ Ioo (0:ℝ) 1 := interior_subset ht
      obtain ⟨_,p,h⟩ := fluxA_d hn l.1 l.2
      exact h.deriv.symm ▸ p
  have sf : StrictMonoOn f (Ioo 0 1) := by
    intro v hv w hw h
    exact add_lt_add (pow_lt_pow_left₀ h hv.1.le (by decide : 3 ≠ 0))
      (mul_lt_mul_of_pos_left (strict hv hw h) hm)
  obtain ⟨d,hd,hd1⟩ := exists_between (zero_lt_one : (0:ℝ)<1)
  have pd : 0 < fluxA n d := mul_pos (sq_pos_of_pos hd) (vertex_pos hn hd hd1)
  have a : ContinuousAt (fun t : ℝ => t^3 + m*fluxA n d) 1 := by fun_prop
  have l : 1 < (1:ℝ)^3 + m*fluxA n d := by linarith [mul_pos hm pd]
  have ev : ∀ᶠ t : ℝ in 𝓝[<] 1, d < t ∧ 1 < t^3 + m*fluxA n d :=
    eventually_nhdsWithin_of_eventually_nhds
      ((eventually_gt_nhds hd1).and (a.eventually (lt_mem_nhds l)))
  obtain ⟨b,⟨hdb,hb⟩,hb1⟩ := (ev.and (show ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 from self_mem_nhdsWithin)).exists
  have hb0 := hd.trans hdb
  have high : 1 < f b := hb.trans (add_lt_add_left
    (mul_lt_mul_of_pos_left (strict ⟨hd,hd1⟩ ⟨hb0,hb1⟩ hdb) hm) _)
  obtain ⟨r,hr,e⟩ := intermediate_value_Ioo hb0.le
    (c.mono (fun t ht => ⟨ht.1,ht.2.trans_lt hb1⟩))
    (show (1:ℝ) ∈ Ioo (f 0) (f b) from ⟨by simp [f,fluxA],high⟩)
  have h : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1,hr.2.trans hb1⟩
  exact ⟨r,h,fun t ht => ⟨fun eq => sf.injOn ht h (eq.trans e.symm),fun eq => eq.symm ▸ e⟩⟩

end RingCount
