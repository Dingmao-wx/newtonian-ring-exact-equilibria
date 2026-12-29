import Polygon.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open Real Set Filter Polygon
open scoped Topology
namespace RingCount

def eqn (m : ℝ) (g : ℝ → ℝ) (r : ℝ) := r ^ 3 + m * (r ^ 2 * g r) = 1

def H (g : ℝ → ℝ) (r : ℝ) := r ^ 2 * g r / (1 - r ^ 3)

lemma cube_lt {r : ℝ} (hr : r < 1) : r ^ 3 < 1 := by
  nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < r^2+r+1 by nlinarith [sq_nonneg (r+1/2)])]

lemma eqn_H {m r : ℝ} {g : ℝ → ℝ} (hm : 0 < m) (hr : r < 1) :
    eqn m g r ↔ H g r = 1 / m := by
  rw [eqn, H, div_eq_div_iff (sub_pos.mpr (cube_lt hr)).ne' hm.ne']
  constructor <;> intro h <;> linarith

lemma large {x : ℝ} (hx : 0 < x) : ∀ᶠ m : ℝ in atTop, 0 < m ∧ 1 / m < x := by
  filter_upwards [eventually_gt_atTop (1 / x)] with m hm
  have hm' := lt_trans (by positivity : 0 < 1 / x) hm
  exact ⟨hm', (div_lt_iff₀ hm').mpr (by rw [mul_comm]; exact (div_lt_iff₀ hx).mp hm)⟩

lemma local_deriv {g : ℝ → ℝ} {x : ℝ} (hc : ContDiffAt ℝ 1 g x)
    {s : Set ℝ} (hs : s ∈ 𝓝 (deriv g x)) :
    ∃ a b, x ∈ Ioo a b ∧ ContinuousOn g (Ioo a b) ∧ ∀ t ∈ Ioo a b, deriv g t ∈ s := by
  have ev : Continuous (fun L : ℝ →L[ℝ] ℝ => L 1) := continuous_id.clm_apply continuous_const
  have h : ContinuousAt (deriv g) x :=
    ev.continuousAt.comp (hc.fderiv_right (m := 0) (by norm_num)).continuousAt
  obtain ⟨a,b,hx,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hc.eventually (by simp)).and (h.eventually hs) : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 1 g t ∧ deriv g t ∈ s)
  exact ⟨a,b,hx,fun t ht => (hsub ht).1.continuousAt.continuousWithinAt,
    fun t ht => (hsub ht).2⟩

lemma start {g : ℝ → ℝ} (h0 : g 0 = 0) (hc : ContDiffAt ℝ 1 g 0)
    (hd : 0 < deriv g 0) {u : ℝ} (hu : 0 < u) :
    ∃ d ∈ Ioo (0 : ℝ) u, 0 < g d ∧
      ∀ᶠ m : ℝ in atTop, ∃ x ∈ Ioo (0 : ℝ) d, eqn m g x ∧
        ∀ t ∈ Ioo (0 : ℝ) d, eqn m g t → t = x := by
  obtain ⟨a,b,hab,hc',hd'⟩ := local_deriv hc (lt_mem_nhds hd)
  obtain ⟨d,h0d,hdu⟩ := exists_between (lt_min hu hab.2)
  obtain ⟨hdu,hdb⟩ := lt_min_iff.mp hdu
  have sub : Icc 0 d ⊆ Ioo a b := fun _ ht => ⟨hab.1.trans_le ht.1, ht.2.trans_lt hdb⟩
  have inc : StrictMonoOn g (Icc 0 d) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc'.mono sub)
      (fun x hx => hd' x (sub (interior_subset hx)))
  have hgd := inc (left_mem_Icc.mpr h0d.le) (right_mem_Icc.mpr h0d.le) h0d
  rw [h0] at hgd
  refine ⟨d, ⟨h0d,hdu⟩, hgd, ?_⟩
  filter_upwards [large (mul_pos (sq_pos_of_pos h0d) hgd)] with m hm
  let f := fun r : ℝ => r^3 + m * (r^2 * g r)
  have cf : ContinuousOn f (Icc 0 d) :=
    (continuousOn_id.pow 3).add (continuousOn_const.mul ((continuousOn_id.pow 2).mul (hc'.mono sub)))
  have hf : 1 ∈ Ioo (f 0) (f d) := by
    refine ⟨by simp [f], ?_⟩
    have h := (div_lt_iff₀ hm.1).mp hm.2
    dsimp [f]
    linarith [pow_pos h0d 3]
  obtain ⟨x,hx,hfx⟩ := intermediate_value_Ioo h0d.le cf hf
  have mono : StrictMonoOn f (Ioo 0 d) := by
    intro y hy z hz hyz
    have gy := inc (left_mem_Icc.mpr h0d.le) (Ioo_subset_Icc_self hy) hy.1
    rw [h0] at gy
    apply add_lt_add_of_lt_of_le (pow_lt_pow_left₀ hyz hy.1.le (by decide : 3 ≠ 0))
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hy.1.le hyz.le 2)
      (inc (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hz) hyz).le gy.le (sq_nonneg _)) hm.1.le
  exact ⟨x,hx,hfx,fun t ht he => mono.injOn ht hx (he.trans hfx.symm)⟩

lemma falling {g : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hz : g p = 0) (hc : ContDiffAt ℝ 1 g p) (hd : deriv g p < 0) :
    ∃ b ∈ Ioo (0 : ℝ) p, ContinuousOn (H g) (Icc b p) ∧ StrictAntiOn (H g) (Icc b p) := by
  have hne := (sub_pos.mpr (cube_lt hp1)).ne'
  have cH : ContDiffAt ℝ 1 (H g) p :=
    ((contDiffAt_id.pow 2).mul hc).div (contDiffAt_const.sub (contDiffAt_id.pow 3)) hne
  have dn : deriv (H g) p < 0 := by
    have i := hasDerivAt_id' p
    have dh := ((i.pow 2).mul (hc.differentiableAt le_rfl).hasDerivAt).div
      ((i.pow 3).const_sub 1) hne
    unfold H
    rw [dh.deriv]
    simp only [hz, mul_zero, zero_mul, zero_add, sub_zero]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sq_pos_of_pos hp) hd) (sub_pos.mpr (cube_lt hp1)))
      (sq_pos_of_ne_zero hne)
  obtain ⟨a,u,hp',cc,dd⟩ := local_deriv cH (gt_mem_nhds dn)
  obtain ⟨b,hl,hb⟩ := exists_between (max_lt hp hp'.1)
  have sub : Icc b p ⊆ Ioo a u := fun _ ht =>
    ⟨(max_lt_iff.mp hl).2.trans_le ht.1, ht.2.trans_lt hp'.2⟩
  exact ⟨b, ⟨(max_lt_iff.mp hl).1,hb⟩, cc.mono sub, strictAntiOn_of_deriv_neg
    (convex_Icc _ _) (cc.mono sub) (fun t ht => dd t (sub (interior_subset ht)))⟩

end RingCount
