import RingCount.Local

noncomputable section
open Real Set Filter Polygon
namespace RingCount

lemma inside_two {g : ℝ → ℝ} (h0 : g 0 = 0) (hc : ContDiffAt ℝ 1 g 0)
    (hd : 0 < deriv g 0) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hz : g p = 0) (cp : ContDiffAt ℝ 1 g p) (dp : deriv g p < 0)
    (hu : ∀ r, 0 < r → r < 1 → g r = 0 → r = p)
    (cg : ContinuousOn g (Icc 0 1)) (hn : g 1 < 0) :
    ∀ᶠ m : ℝ in atTop, ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < 1 ∧
      ∀ r ∈ Ioo (0:ℝ) 1, eqn m g r ↔ r = x ∨ r = y := by
  obtain ⟨b,hb,ch,dec⟩ := falling hp hp1 hz cp dp
  obtain ⟨d,hdd,hgd,first⟩ := start h0 hc hd hb.1
  obtain ⟨hd0,hdb⟩ := hdd
  obtain ⟨hb0,hbp⟩ := hb
  have hb1 := hbp.trans hp1
  have sub : Icc d b ⊆ Icc (0:ℝ) 1 :=
    fun _ ht => ⟨hd0.le.trans ht.1,ht.2.trans hb1.le⟩
  have cont : ContinuousOn (H g) (Icc d b) := by
    exact ((continuousOn_id.pow 2).mul (cg.mono sub)).div
      (continuousOn_const.sub (continuousOn_id.pow 3))
      (fun t ht => (sub_pos.mpr (cube_lt (ht.2.trans_lt hb1))).ne')
  obtain ⟨w,hw,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hdb.le) cont
  have hw0 := hd0.trans_le hw.1
  have hw1 := hw.2.trans_lt hb1
  have hwg : 0 < g w := by
    by_contra! no
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc' hw.1
      (cg.mono (Icc_subset_Icc hd0.le hw1.le)) (show (0:ℝ) ∈ Icc (g w) (g d) from ⟨no,hgd.le⟩)
    exact (ht.2.trans_lt (hw.2.trans_lt hbp)).ne
      (hu t (hd0.trans_le ht.1) (ht.2.trans_lt hw1) e)
  have hwH : 0 < H g w := div_pos (mul_pos (sq_pos_of_pos hw0) hwg)
    (sub_pos.mpr (cube_lt hw1))
  filter_upwards [first,large hwH] with m hfirst hm
  obtain ⟨x,hx,ex,ux⟩ := hfirst
  have hHp : H g p = 0 := by simp [H,hz]
  have lo : H g p < 1 / m := hHp.symm ▸ one_div_pos.mpr hm.1
  have hsmall (t : ℝ) (ht : t ∈ Icc d b) : 1 / m < H g t := hm.2.trans_le (hmin ht)
  obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo' hbp.le ch
    (show 1 / m ∈ Ioo (H g p) (H g b) from ⟨lo,hsmall b (right_mem_Icc.mpr hdb.le)⟩)
  refine ⟨x,y,hx.1,hx.2.trans (hdb.trans hy.1),hy.2.trans hp1,fun r hr => ?_⟩
  constructor
  · intro e
    by_cases h : r < d
    · exact Or.inl (ux r ⟨hr.1,h⟩ e)
    have he := (eqn_H hm.1 hr.2).mp e
    by_cases h' : r ≤ b
    · exact False.elim ((hsmall r ⟨le_of_not_gt h,h'⟩).ne he.symm)
    by_cases h'' : r ≤ p
    · exact Or.inr (dec.injOn ⟨le_of_not_ge h',h''⟩ (Ioo_subset_Icc_self hy) (he.trans ey.symm))
    have pos : 0 < g r := by
      have hs : 0 < r^2 * g r := by
        have hpos : 0 < H g r := he.symm ▸ one_div_pos.mpr hm.1
        exact (by simpa using (lt_div_iff₀ (sub_pos.mpr (cube_lt hr.2))).mp hpos)
      exact pos_of_mul_pos_right hs (sq_nonneg r)
    obtain ⟨t,ht,et⟩ := intermediate_value_Ioo' hr.2.le
      (cg.mono (Icc_subset_Icc hr.1.le le_rfl)) (show (0:ℝ) ∈ Ioo (g 1) (g r) from ⟨hn,pos⟩)
    exact False.elim ((lt_of_not_ge h'').trans ht.1 |>.ne
      (hu t (hr.1.trans ht.1) ht.2 et).symm)
  · rintro (rfl | rfl)
    · exact ex
    · exact (eqn_H hm.1 hr.2).mpr ey

lemma inside_one {g : ℝ → ℝ} (h0 : g 0 = 0) (hc : ContDiffAt ℝ 1 g 0)
    (hd : 0 < deriv g 0) {q : ℝ → ℝ} (cq : ContinuousOn q (Icc 0 1))
    (hq : ∀ r ∈ Ioo (0:ℝ) 1, 0 < q r ∧ q r ≤ g r) (hq1 : 0 < q 1) :
    ∀ᶠ m : ℝ in atTop, ∃ x ∈ Ioo (0:ℝ) 1,
      ∀ r ∈ Ioo (0:ℝ) 1, eqn m g r ↔ r = x := by
  obtain ⟨d,⟨hd0,hd1⟩,_,first⟩ := start h0 hc hd zero_lt_one
  obtain ⟨w,hw,minw⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hd1.le)
    (cq.mono (Icc_subset_Icc hd0.le le_rfl))
  have pos : 0 < q w := by
    rcases hw.2.eq_or_lt with e|l
    · exact e.symm ▸ hq1
    exact (hq w ⟨hd0.trans_le hw.1,l⟩).1
  filter_upwards [first, large (mul_pos (sq_pos_of_pos hd0) pos)] with m hfirst hm
  obtain ⟨x,hx,ex,ux⟩ := hfirst
  refine ⟨x,⟨hx.1,hx.2.trans hd1⟩,fun r hr => ⟨fun he => ?_,fun h => h.symm ▸ ex⟩⟩
  rcases lt_or_ge r d with h|h
  · exact ux r ⟨hr.1,h⟩ he
  have hh : q w ≤ g r := (minw (show r ∈ Icc d 1 from ⟨h,hr.2.le⟩)).trans (hq r hr).2
  have low := hm.2.trans_le (mul_le_mul (pow_le_pow_left₀ hd0.le h 2) hh pos.le (sq_nonneg _))
  have he' := (div_lt_iff₀ hm.1).mp low
  unfold eqn at he
  linarith [pow_pos hr.1 3]

end RingCount
