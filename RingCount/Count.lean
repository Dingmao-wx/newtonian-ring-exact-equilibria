import RingCount.Outer
import RingCount.Reduction

noncomputable section
open Real Polygon Set Filter
namespace RingCount

variable {n : ℕ} {m : ℝ}

def roots (n : ℕ) (m θ : ℝ) : Set ℝ :=
  {r | 0 < r ∧ r ≠ 1 ∧ eqn m (radial n θ) r}

def A (n : ℕ) := angle n '' (↑(Finset.range n) : Set ℕ)
def B (n : ℕ) := mid n '' (↑(Finset.range n) : Set ℕ)

def coords (n : ℕ) (m : ℝ) : Set (ℝ × ℝ) :=
  (A n ×ˢ roots n m 0) ∪ (B n ×ˢ roots n m (π/n))

lemma A_size (hn : 3 ≤ n) : (A n).Finite ∧ (A n).ncard = n := by
  have inj : InjOn (angle n) (↑(Finset.range n) : Set ℕ) := by
    intro i _ j _ eq
    have h := congrArg (fun t : ℝ => n*t) eq
    dsimp only at h
    rw [scale_angle hn,scale_angle hn] at h
    have e : (i:ℝ) = j := by linarith [mul_right_cancel₀ pi_pos.ne' h]
    exact_mod_cast e
  exact ⟨(Finset.finite_toSet _).image _,by rw [A,ncard_image_of_injOn inj,ncard_coe_Finset,Finset.card_range]⟩

lemma B_size (hn : 3 ≤ n) : (B n).Finite ∧ (B n).ncard = n := by
  have inj : InjOn (mid n) (↑(Finset.range n) : Set ℕ) := by
    intro i hi j hj e
    exact mid_inj hn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (congrArg cos e) (congrArg sin e)
  exact ⟨(Finset.finite_toSet _).image _,by rw [B,ncard_image_of_injOn inj,ncard_coe_Finset,Finset.card_range]⟩

lemma separate (hn : 3 ≤ n) : Disjoint (A n) (B n) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,_,rfl⟩ ⟨j,_,e⟩
  have h := angle_cos hn i
  rw [← e,scale_mid hn,show (2*(j:ℝ)+1)*π = π + j*(2*π) by ring,
    cos_add_nat_mul_two_pi,cos_pi] at h
  norm_num at h

lemma bounds (hn : 3 ≤ n) {t : ℝ × ℝ} (h : t ∈ coords n m) :
    t.1 ∈ Ico 0 (2*π) ∧ 0 < t.2 := by
  rcases h with h | h
  · refine ⟨?_,h.2.1⟩
    obtain ⟨j,hj,e⟩ := h.1
    rw [← e]
    have b := (mid_bounds hn (Finset.mem_range.mp hj)).2
    unfold mid at b
    exact ⟨by unfold angle; positivity,by linarith [show 0 < π / n by positivity]⟩
  · refine ⟨?_,h.2.1⟩
    obtain ⟨j,hj,e⟩ := h.1
    rw [← e]
    exact mid_bounds hn (Finset.mem_range.mp hj)

def decode (t : ℝ × ℝ) := polar t.1 t.2

lemma inject (hn : 3 ≤ n) : InjOn decode (coords n m) := by
  intro p hp q hq e
  have a := bounds hn hp
  have b := bounds hn hq
  have d := polar_inj a.1 b.1 a.2 b.2 e
  exact Prod.ext d.1 d.2

lemma roots_shift (hn : 3 ≤ n) (m t : ℝ) (j : ℕ) :
    roots n m (t + angle n j) = roots n m t := by
  have e := funext (fun r => radial_period hn t r j)
  rw [roots,roots,e]

lemma description (hn : 3 ≤ n) (hm : 0 < m) :
    critical n m = decode '' coords n m := by
  ext p
  constructor
  · intro h
    obtain ⟨t,r,hl,hu,hr,rfl⟩ := represent h.1.1
    have hne : r ≠ 1 := by rintro rfl; exact no_circle hn hm t h
    obtain ⟨e,s⟩ := (polar_iff hn hm t hr hne).mp h
    have root : r ∈ roots n m t := ⟨hr,hne,e⟩
    refine ⟨(t,r),?_,rfl⟩
    rcases classify hn hl hu s with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
    · have a := roots_shift hn m 0 j
      rw [zero_add] at a
      rw [a] at root
      exact Or.inl ⟨⟨j,Finset.mem_range.mpr hj,rfl⟩,root⟩
    · rw [mid,roots_shift hn] at root
      exact Or.inr ⟨⟨j,Finset.mem_range.mpr hj,rfl⟩,root⟩
  · rintro ⟨⟨t,r⟩,h,rfl⟩
    suffices r ∈ roots n m t ∧ sin (n*t) = 0 from
      (polar_iff hn hm t this.1.1 this.1.2.1).mpr ⟨this.1.2.2,this.2⟩
    change (t ∈ A n ∧ r ∈ roots n m 0) ∨ (t ∈ B n ∧ r ∈ roots n m (π/n)) at h
    rcases h with ⟨⟨j,_,rfl⟩,h⟩|⟨⟨j,_,rfl⟩,h⟩
    · have a := roots_shift hn m 0 j
      rw [zero_add] at a
      rw [a,scale_angle hn]
      refine ⟨h,?_⟩
      convert sin_nat_mul_pi (2*j) using 1
      push_cast
      ring
    · refine ⟨?_,mid_sin hn⟩
      rw [mid,roots_shift hn]
      exact h

lemma A_count (hn : 3 ≤ n) : ∀ᶠ m : ℝ in atTop,
    (roots n m 0).Finite ∧ (roots n m 0).ncard = 2 := by
  filter_upwards [A_inner hn,eventually_gt_atTop (0:ℝ)] with m h hm
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨z,hz,ez⟩ := exterior hn 0 hm
  have he : roots n m 0 = {x,z} := by
    ext r
    simp only [roots,mem_setOf_eq,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨hr,ne,e⟩
      rcases lt_or_gt_of_ne ne with l|g
      · exact Or.inl ((ex r ⟨hr,l⟩).mp e)
      exact Or.inr ((ez r g).mp e)
    · rintro (rfl|rfl)
      · exact ⟨hx.1,hx.2.ne,(ex _ hx).mpr rfl⟩
      exact ⟨zero_lt_one.trans hz,hz.ne',(ez _ hz).mpr rfl⟩
  rw [he]
  exact ⟨(finite_singleton _).insert _,ncard_pair (hx.2.trans hz).ne⟩

lemma B_count (hn : 3 ≤ n) : ∀ᶠ m : ℝ in atTop,
    (roots n m (π/n)).Finite ∧ (roots n m (π/n)).ncard = 3 := by
  filter_upwards [B_inner hn,eventually_gt_atTop (0:ℝ)] with m h hm
  obtain ⟨x,y,hx,hxy,hy,ex⟩ := h
  obtain ⟨z,hz,ez⟩ := exterior hn (π/n) hm
  have he : roots n m (π/n) = insert z {x,y} := by
    ext r
    simp only [roots,mem_setOf_eq,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨hr,ne,e⟩
      rcases lt_or_gt_of_ne ne with l|g
      · exact Or.inr ((ex r ⟨hr,l⟩).mp e)
      exact Or.inl ((ez r g).mp e)
    · rintro (rfl|rfl|rfl)
      · exact ⟨zero_lt_one.trans hz,hz.ne',(ez _ hz).mpr rfl⟩
      · exact ⟨hx,(hxy.trans hy).ne,(ex _ ⟨hx,hxy.trans hy⟩).mpr (Or.inl rfl)⟩
      exact ⟨hx.trans hxy,hy.ne,(ex _ ⟨hx.trans hxy,hy⟩).mpr (Or.inr rfl)⟩
  rw [he]
  have hnz : z ∉ ({x,y} : Set ℝ) := by simp [(hxy.trans (hy.trans hz)).ne',(hy.trans hz).ne']
  have hf := (finite_singleton y).insert x
  exact ⟨hf.insert _,by rw [ncard_insert_of_not_mem hnz hf,ncard_pair hxy.ne]⟩

theorem exact_count (n : ℕ) (hn : 3 ≤ n) :
    ∃ M : ℝ, 0 < M ∧ ∀ m : ℝ, M < m →
      (critical n m).Finite ∧ (critical n m).ncard = 5 * n := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((A_count hn).and (B_count hn))
  refine ⟨max 1 b,lt_max_of_lt_left zero_lt_one,fun m hm => ?_⟩
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hm
  obtain ⟨⟨fa,ca⟩,⟨fb,cb⟩⟩ := hb m h2.le
  have s := A_size hn
  have t := B_size hn
  have da := s.1.prod fa
  have db := t.1.prod fb
  have dis : Disjoint (A n ×ˢ roots n m 0) (B n ×ˢ roots n m (π/n)) :=
    Set.disjoint_left.mpr fun _ ha hb' => Set.disjoint_left.mp (separate hn) ha.1 hb'.1
  rw [description hn (zero_lt_one.trans h1)]
  refine ⟨(da.union db).image _,?_⟩
  rw [ncard_image_of_injOn (inject hn),coords,ncard_union_eq dis da db,
    ncard_prod,ncard_prod,ca,cb,s.2,t.2]
  omega

end RingCount
