import RingCount.MassKernel

noncomputable section
open Real Polygon Set Filter MeasureTheory
open scoped Topology
namespace RingCount

variable {n : ℕ} {x y b : ℝ}

def shifted (n : ℕ) (b z : ℝ) := Q n (π/n) z + b/(z-apothem n)^3
def transform (q : ℝ → ℝ) (x : ℝ) := ∫ t : ℝ, q (x+t^2)

lemma shift_order (hn : 3 ≤ n) (hb : 0 ≤ b) (hx : 1 < x) (hxy : x < y)
    (hy : shifted n b y ≤ 0) : shifted n b x < shifted n b y := by
  have dx : 0 < x-apothem n := sub_pos.mpr ((cos_le_one _).trans_lt hx)
  have dy : 0 < y-apothem n := by linarith
  have step := weighted_step hn hx hxy (show Q n (π/n) y ≤ 0 by
    unfold shifted at hy
    linarith [div_nonneg hb (pow_pos dy 3).le])
  have aux (z : ℝ) (hz : 0 < z-apothem n) :
      (z-apothem n)^3 * shifted n b z = (z-apothem n)^3*Q n (π/n) z + b := by
    rw [shifted,mul_add,mul_div_cancel₀ _ (pow_ne_zero _ hz.ne')]
  apply lt_of_mul_lt_mul_left _ (pow_pos dx 3).le
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonpos_right
    (pow_le_pow_left₀ dx.le (sub_le_sub_right hxy.le _) 3) hy)
  rw [aux x dx,aux y dy]
  exact add_lt_add_right step _

lemma shift_cont (n : ℕ) (b : ℝ) : ContinuousOn (shifted n b) (Ioi 1) := by
  have pos (z : ℝ) (hz : z ∈ Ioi (1:ℝ)) (j : ℕ) :
      0 < z-c n (π/n) j := sub_pos.mpr ((cos_le_one _).trans_lt hz)
  unfold shifted Q
  apply ContinuousOn.add
  · apply continuousOn_finset_sum
    intro j _
    exact (continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun z hz => (pow_pos (pos z hz j) 2).ne')).add
        (continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 3)
          (fun z hz => (pow_pos (pos z hz j) 3).ne'))
  · exact continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 3)
      (fun z hz => (pow_pos (sub_pos.mpr ((cos_le_one _).trans_lt hz)) 3).ne')

lemma shift_eval (n : ℕ) (b : ℝ) (hx : 1 < x) :
    Integrable (fun t : ℝ => shifted n b (x+t^2)) ∧
    transform (shifted n b) x = transform (Q n (π/n)) x +
      b * (3*π/(8*(x-apothem n)^2*√(x-apothem n))) := by
  have h : 0 < x-apothem n := sub_pos.mpr ((cos_le_one _).trans_lt hx)
  have e : (fun t : ℝ => shifted n b (x+t^2)) =
      fun t => Q n (π/n) (x+t^2) + b * (1 / (x-apothem n+t^2)^3) := by
    funext t
    rw [shifted,add_sub_right_comm,mul_one_div]
  have s := (mom3_int h).const_mul b
  constructor
  · rw [e]; exact (q_integrable n hx).add s
  · unfold transform
    rw [e,integral_add (q_integrable n hx) s, integral_const_mul,mom3 h]

private lemma positive_integral {q : ℝ → ℝ} (hc : ContinuousOn q (Ioi 1))
    (hi : ∀ z, 1 < z → Integrable (fun t : ℝ => q (z+t^2))) (hx : 1 < x)
    (hp : ∀ z, x ≤ z → 0 < q z) : 0 < transform q x := by
  have h : Continuous (fun t : ℝ => q (x+t^2)) :=
    hc.comp_continuous (f := fun t : ℝ => x+t^2) (by fun_prop)
      (fun t => hx.trans_le (le_add_of_nonneg_right (sq_nonneg t)))
  exact integral_pos_of_integrable_nonneg_nonzero h (hi x hx)
    (fun t => (hp _ (le_add_of_nonneg_right (sq_nonneg t))).le)
    (hp _ (le_add_of_nonneg_right (sq_nonneg 0))).ne'

lemma shift_propagates (hn : 3 ≤ n) (hb : 0 ≤ b) (hx : 1 < x) (hxy : x < y)
    (h : 0 ≤ transform (shifted n b) x) : 0 < transform (shifted n b) y := by
  let q := shifted n b
  have c := shift_cont n b
  have i : ∀ z, 1 < z → Integrable (fun t : ℝ => q (z+t^2)) :=
    fun _ hz => (shift_eval n b hz).1
  have right (v w : ℝ) (hv : 1 < v) (he : 0 ≤ q v) (hw : v < w) : 0 < q w := by
    apply lt_of_not_ge
    intro l
    exact (not_lt_of_ge (l.trans he)) (shift_order hn hb hv hw l)
  by_cases hq : 0 ≤ q x
  · exact positive_integral c i (hx.trans hxy) (fun z hz => right x z hx hq (hxy.trans_le hz))
  have exists_pos : ∃ w, x ≤ w ∧ 0 ≤ q w := by
    by_contra! allneg
    have ng := positive_integral (q := fun z => -q z) c.neg
      (fun z hz => (i z hz).neg) hx (fun z hz => neg_pos.mpr (allneg z hz))
    unfold transform at ng
    rw [integral_neg,neg_pos] at ng
    exact (not_lt_of_ge h) ng
  obtain ⟨w,hw,hwq⟩ := exists_pos
  obtain ⟨a,ha,ez⟩ := intermediate_value_Icc hw (c.mono (fun _ ht => hx.trans_le ht.1))
    (show (0:ℝ) ∈ Icc (q x) (q w) from ⟨(lt_of_not_ge hq).le,hwq⟩)
  have ha1 := hx.trans_le ha.1
  have l (z : ℝ) (hz : 1 < z) (hz' : z < a) : q z < 0 :=
    (shift_order hn hb hz hz' ez.le).trans_le ez.le
  exact abel_transfer ha1 c
    (fun _ ht v hv htv => shift_order hn hb ht.1 htv (l v hv.1 hv.2).le)
    l ez (fun z hz => right a z ha1 ez.ge hz) i hx hxy h

end RingCount
