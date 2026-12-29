import RingCount.Tilt

noncomputable section
open Real Polygon Set
namespace RingCount

def profile (n : ℕ) := H (radial n (π/n))
def level (n : ℕ) (t : ℝ) := {r | r ∈ Ioo 0 (apothem n) ∧ profile n r = t}

variable {n : ℕ} {a x y t : ℝ}

lemma ap_range (hn : 3 ≤ n) : apothem n ∈ Ioo (0:ℝ) 1 := by
  have hn' : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hp : 0 < π/n := by positivity
  have hu := div_lt_div_of_pos_left pi_pos (by norm_num : (0:ℝ) < 2) hn'
  exact ⟨cos_pos_of_mem_Ioo ⟨by linarith,hu⟩,
    by simpa [apothem] using cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0) hu.le hp⟩

lemma prof_nonpos (hn : 3 ≤ n) (ha : apothem n ≤ x) (hx : x < 1) : profile n x ≤ 0 := by
  have l := (ap_range hn).1.trans_le ha
  apply div_nonpos_of_nonpos_of_nonneg _ (sub_pos.mpr (cube_lt hx)).le
  apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
  unfold radial
  apply Finset.sum_nonpos
  intro j hj
  have p := away n j (π/n) l.le hx.ne
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
    ((mid_cos_le hn (Finset.mem_range.mp hj)).trans ha)) (by positivity)

lemma prof_cont (hn : 3 ≤ n) : ContinuousOn (profile n) (Icc 0 (apothem n)) := by
  have sub : Icc (0:ℝ) (apothem n) ⊆ Ioo (-1) 1 :=
    fun _ h => ⟨lt_of_lt_of_le (by norm_num) h.1,h.2.trans_lt (ap_range hn).2⟩
  exact ((continuousOn_id.pow 2).mul ((radial_cont n (π/n)).mono sub)).div
    (continuousOn_const.sub (continuousOn_id.pow 3))
    (fun _ h => (sub_pos.mpr (cube_lt (sub h).2)).ne')

lemma prof_zero (n : ℕ) : profile n 0 = 0 := by simp [profile,H]

lemma peak_exists (hn : 3 ≤ n) :
    ∃ p ∈ Ioo (0:ℝ) (apothem n), 0 < profile n p ∧ IsMaxOn (profile n) (Icc 0 (apothem n)) p := by
  obtain ⟨ha,ha1⟩ := ap_range hn
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha.le) (prof_cont hn)
  obtain ⟨e,h,d⟩ := center hn (π/n)
  obtain ⟨z,hz,hg,_⟩ := start e h d ha
  have pos : 0 < profile n z := div_pos (mul_pos (sq_pos_of_pos hz.1) hg)
    (sub_pos.mpr (cube_lt (hz.2.trans ha1)))
  have pp := pos.trans_le (hmax (Ioo_subset_Icc_self hz))
  refine ⟨p,⟨lt_of_le_of_ne hp.1 ?_,lt_of_not_ge ?_⟩,pp,hmax⟩
  · intro e'
    exact pp.ne ((prof_zero n).symm.trans (congrArg (profile n) e'))
  · exact fun l => (not_le_of_gt pp) (prof_nonpos hn l (hp.2.trans_lt ha1))

lemma distinct_peaks_false (hn : 3 ≤ n) (hx : x ∈ Ioo 0 (apothem n))
    (hy : y ∈ Ioo 0 (apothem n)) (hxy : x < y) (ht : 0 < t)
    (ex : profile n x = t) (ey : profile n y = t)
    (hm : ∀ r ∈ Icc (0:ℝ) (apothem n), profile n r ≤ t) : False := by
  obtain ⟨z,hxz,hzy⟩ := exists_between hxy
  have hz := hm z ⟨(hx.1.trans hxz).le,(hzy.trans hy.2).le⟩
  have hz' := lt_of_le_of_ne hz (fun e => no_three_H hn ht hx.1 hxz hzy hy.2 ex e ey)
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt ht hz')
  obtain ⟨hs0,hzs⟩ := max_lt_iff.mp hs
  have top : s < profile n x := ex.symm ▸ hs'
  have low : profile n 0 < s := by rw [prof_zero]; exact hs0
  have c := prof_cont hn
  obtain ⟨i,hi,ei⟩ := intermediate_value_Ioo hx.1.le
    (c.mono (Icc_subset_Icc le_rfl hx.2.le)) (show s ∈ Ioo _ _ from ⟨low,top⟩)
  obtain ⟨j,hj,ej⟩ := intermediate_value_Ioo' hxz.le
    (c.mono (Icc_subset_Icc hx.1.le (hzy.trans hy.2).le)) (show s ∈ Ioo _ _ from ⟨hzs,top⟩)
  obtain ⟨k,hk,ek⟩ := intermediate_value_Ioo hzy.le
    (c.mono (Icc_subset_Icc (hx.1.trans hxz).le hy.2.le))
    (show s ∈ Ioo _ _ from ⟨hzs,ey.symm ▸ hs'⟩)
  exact no_three_H hn hs0 hi.1 (hi.2.trans hj.1) (hj.2.trans hk.1) (hk.2.trans hy.2) ei ej ek

lemma level_pair (hn : 3 ≤ n) (ht : 0 < t) (lx : x ∈ level n t)
    (ly : y ∈ level n t) (h : x < y) : level n t = {x,y} := by
  ext z
  simp only [mem_insert_iff,mem_singleton_iff]
  constructor
  · intro hz
    rcases lt_trichotomy z x with h1|e|h1
    · exact False.elim (no_three_H hn ht hz.1.1 h1 h ly.1.2 hz.2 lx.2 ly.2)
    · exact Or.inl e
    rcases lt_trichotomy z y with h2|e|h2
    · exact False.elim (no_three_H hn ht lx.1.1 h1 h2 ly.1.2 lx.2 hz.2 ly.2)
    · exact Or.inr e
    exact False.elim (no_three_H hn ht lx.1.1 h h2 hz.1.2 lx.2 ly.2 hz.2)
  · rintro (rfl|rfl) <;> assumption

lemma level_shapes (hn : 3 ≤ n) (hx : x ∈ Ioo 0 (apothem n))
    (pos : 0 < profile n x) (hm : IsMaxOn (profile n) (Icc 0 (apothem n)) x) :
    (∀ t, profile n x < t → level n t = ∅) ∧ level n (profile n x) = {x} ∧
    ∀ t, 0 < t → t < profile n x → ∃ i j : ℝ, i < j ∧ level n t = {i,j} := by
  refine ⟨?_,?_,?_⟩
  · intro s hs
    ext r
    apply iff_of_false _ (by simp)
    intro hr
    exact (not_le_of_gt hs) (hr.2.ge.trans (hm (Ioo_subset_Icc_self hr.1)))
  · ext r
    rw [mem_singleton_iff]
    constructor
    · intro hr
      rcases lt_trichotomy r x with l|e|l
      · exact False.elim (distinct_peaks_false hn hr.1 hx l pos hr.2 rfl (fun _ h => hm h))
      · exact e
      exact False.elim (distinct_peaks_false hn hx hr.1 l pos rfl hr.2 (fun _ h => hm h))
    · rintro rfl; exact ⟨hx,rfl⟩
  · intro s hs hs'
    have endpt := prof_nonpos hn le_rfl (ap_range hn).2
    obtain ⟨i,hi,ei⟩ := intermediate_value_Ioo hx.1.le
      ((prof_cont hn).mono (Icc_subset_Icc le_rfl hx.2.le))
      (show s ∈ Ioo (profile n 0) (profile n x) from ⟨by rwa [prof_zero],hs'⟩)
    obtain ⟨j,hj,ej⟩ := intermediate_value_Ioo' hx.2.le
      ((prof_cont hn).mono (Icc_subset_Icc hx.1.le le_rfl))
      (show s ∈ Ioo _ _ from ⟨endpt.trans_lt hs,hs'⟩)
    have l := hi.2.trans hj.1
    exact ⟨i,j,l,level_pair hn hs ⟨⟨hi.1,hi.2.trans hx.2⟩,ei⟩
      ⟨⟨hx.1.trans hj.1,hj.2⟩,ej⟩ l⟩

end RingCount
