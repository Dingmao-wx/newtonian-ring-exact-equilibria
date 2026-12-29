import RingCount.Plane

noncomputable section
open Real Polygon Finset
namespace RingCount

variable {n : ℕ} {m r θ : ℝ}

lemma invert_angle (n : ℕ) (θ : ℝ) (hr : 1 < r) :
    angular n θ (1/r) = r^3 * angular n θ r := by
  have h : 0 < r := by linarith
  unfold angular
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : D n θ (1/r) j = D n θ r j / r^2 := by
    unfold D; field_simp; ring
  have hd := away n j θ h.le hr.ne'
  rw [he,sqrt_div hd.le,sqrt_sq h.le]
  have hs := sqrt_pos.mpr hd
  field_simp
  ring

lemma all_angles (hn : 3 ≤ n) (θ : ℝ) (hr : 0 < r) (hne : r ≠ 1) :
    angular n θ r = 0 ↔ sin (n*θ) = 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact angular_zero_iff hn θ hr h
  have e := angular_zero_iff hn θ (one_div_pos.mpr hr) ((div_lt_iff₀ hr).mpr (by simpa using h))
  rw [invert_angle n θ h, mul_eq_zero, or_iff_right (pow_ne_zero 3 hr.ne')] at e
  exact e

lemma reg_polar (n : ℕ) (θ : ℝ) (hr : 0 < r) (hne : r ≠ 1) :
    regular n (polar θ r) := by
  constructor
  · intro e
    have h := ds_zero θ r
    rw [e] at h
    simp [ds] at h
    exact (sq_pos_of_pos hr).ne h
  · intro j _ e
    have h := away n j θ hr.le hne
    rw [← ds_source,e] at h
    simp [ds] at h

lemma no_circle (hn : 3 ≤ n) (hm : 0 < m) (θ : ℝ) :
    polar θ 1 ∉ critical n m := by
  rintro ⟨h,g⟩
  have hneg : radial n θ 1 < 0 := by
    unfold radial
    apply Finset.sum_neg _ ⟨0,mem_range.mpr (by omega)⟩
    intro j hj
    have d := ds_pos (h.2 j (mem_range.mp hj))
    rw [ds_source] at d
    apply div_neg_of_neg_of_pos _ (by positivity)
    unfold D at d
    linarith
  have f := (components n m θ zero_lt_one).1
  rw [(gradient m h).unique g,ContinuousLinearMap.zero_apply] at f
  linarith [mul_neg_of_pos_of_neg hm hneg]

lemma polar_iff (hn : 3 ≤ n) (hm : 0 < m) (θ : ℝ) (hr : 0 < r) (hne : r ≠ 1) :
    polar θ r ∈ critical n m ↔ eqn m (radial n θ) r ∧ sin (n*θ) = 0 := by
  have h := reg_polar n θ hr hne
  have e : polar θ r ∈ critical n m ↔ grad n m (polar θ r) = 0 :=
    ⟨fun q => (gradient m h).unique q.2,fun q => ⟨h,q ▸ gradient m h⟩⟩
  rw [e,basis_zero _ θ,(components n m θ hr).1,(components n m θ hr).2,
    mul_eq_zero,or_iff_right (neg_ne_zero.mpr hm.ne'),all_angles hn θ hr hne]
  apply and_congr_left
  intro _
  unfold eqn
  field_simp
  constructor <;> intro h' <;> linarith

lemma represent {p : E} (h : p ≠ 0) :
    ∃ θ r : ℝ, 0 ≤ θ ∧ θ < 2*π ∧ 0 < r ∧ p = polar θ r := by
  have nz : (p.1,p.2,(0:ℝ)) ≠ (0:Point) := by
    intro e
    exact h (Prod.ext (congrArg (fun q : Point => q.1) e) (congrArg (fun q : Point => q.2.1) e))
  obtain ⟨hr,θ,hl,hu,eq⟩ := plane_ray rfl nz
  exact ⟨θ,_,hl,hu,hr,Prod.ext (congrArg (fun q : Point => q.1) eq)
    (congrArg (fun q : Point => q.2.1) eq)⟩

lemma polar_inj {s φ : ℝ} (hθ : θ ∈ Set.Ico 0 (2*π)) (hφ : φ ∈ Set.Ico 0 (2*π))
    (hr : 0 < r) (hs : 0 < s) (h : polar θ r = polar φ s) : θ = φ ∧ r = s := by
  have q := congrArg (ds 0) h
  rw [ds_zero,ds_zero] at q
  have hrad : r = s := by nlinarith
  subst s
  have hc : cos θ = cos φ := mul_left_cancel₀ hr.ne' (congrArg Prod.fst h)
  have ht : sin θ = sin φ := mul_left_cancel₀ hr.ne' (congrArg Prod.snd h)
  have eq : cos (θ-φ) = 1 := by
    rw [cos_sub,hc,ht]
    nlinarith [cos_sq_add_sin_sq φ]
  exact ⟨sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [hθ.1,hφ.2]) (by linarith [hφ.1,hθ.2])).mp eq),rfl⟩

end RingCount
