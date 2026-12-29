import RingCount.VertexLaw
import RingCount.Profile

/-! The complete fixed-coefficient classification. Here n counts the polygon vertices. -/
noncomputable section
open Real Polygon Set
namespace RingCount

variable {n : ℕ} {m p : ℝ}

lemma vertex_two (hn : 3 ≤ n) (hm : 0 < m) :
    (roots n m 0).Finite ∧ (roots n m 0).ncard = 2 := by
  obtain ⟨x,hx,ex⟩ := A_all hn hm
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

lemma midpoint_roots (hn : 3 ≤ n) (hm : 0 < m) :
    ∃ z : ℝ, 1 < z ∧ roots n m (π/n) = insert z (level n (1/m)) := by
  obtain ⟨z,hz,ez⟩ := exterior hn (π/n) hm
  refine ⟨z,hz,?_⟩
  ext r
  rw [mem_insert_iff]
  constructor
  · rintro ⟨hr,ne,e⟩
    rcases lt_or_gt_of_ne ne with l|g
    · have h : profile n r = 1/m := (eqn_H hm l).mp e
      have a : r < apothem n := by
        apply lt_of_not_ge
        intro bad
        have he := prof_nonpos hn bad l
        rw [h] at he
        exact (not_le_of_gt (one_div_pos.mpr hm)) he
      exact Or.inr ⟨⟨hr,a⟩,h⟩
    exact Or.inl ((ez r g).mp e)
  · rintro (rfl|⟨⟨hr,ha⟩,h⟩)
    · exact ⟨zero_lt_one.trans hz,hz.ne',(ez _ hz).mpr rfl⟩
    have l := ha.trans (ap_range hn).2
    exact ⟨hr,l.ne,(eqn_H hm l).mpr h⟩

theorem count_level (hn : 3 ≤ n) (hm : 0 < m) (hf : (level n (1/m)).Finite) :
    (critical n m).Finite ∧ (critical n m).ncard = (3 + (level n (1/m)).ncard) * n := by
  obtain ⟨fa,ca⟩ := vertex_two hn hm
  obtain ⟨z,hz,e⟩ := midpoint_roots hn hm
  have ne : z ∉ level n (1/m) := fun h => (not_lt_of_ge hz.le) (h.1.2.trans (ap_range hn).2)
  have s := A_size hn
  have t := B_size hn
  have da := s.1.prod fa
  have db : (B n ×ˢ roots n m (π/n)).Finite := t.1.prod (e.symm ▸ hf.insert z)
  have dis : Disjoint (A n ×ˢ roots n m 0) (B n ×ˢ roots n m (π/n)) :=
    Set.disjoint_left.mpr fun _ h k => Set.disjoint_left.mp (separate hn) h.1 k.1
  rw [description hn hm]
  refine ⟨(da.union db).image _,?_⟩
  rw [ncard_image_of_injOn (inject hn),coords,ncard_union_eq dis da db,
    ncard_prod,ncard_prod,ca,e,ncard_insert_of_not_mem ne hf,s.2,t.2]
  ring

def phases (n : ℕ) (M : ℝ) : Prop :=
  0 < M ∧ ∀ m : ℝ, 0 < m → (critical n m).Finite ∧
    (critical n m).ncard = if m < M then 3*n else if m = M then 4*n else 5*n

theorem at_peak (hn : 3 ≤ n) (hp : p ∈ Ioo 0 (apothem n))
    (pos : 0 < profile n p) (peak : IsMaxOn (profile n) (Icc 0 (apothem n)) p) :
    phases n (1 / profile n p) := by
  obtain ⟨lo,eq,hi⟩ := level_shapes hn hp pos peak
  refine ⟨one_div_pos.mpr pos,fun m hm => ?_⟩
  rcases lt_trichotomy m (1 / profile n p) with l|e|g
  · have h : profile n p < 1/m := by
      rw [lt_div_iff₀ hm,mul_comm]
      exact (lt_div_iff₀ pos).mp l
    have hz := lo _ h
    have c := count_level hn hm (by rw [hz]; exact finite_empty)
    rw [hz,ncard_empty,Nat.add_zero] at c
    rwa [if_pos l]
  · have hz : level n (1/m) = {p} := by simpa [e] using eq
    have c := count_level hn hm (by rw [hz]; exact finite_singleton _)
    rw [hz,ncard_singleton] at c
    rw [if_neg (not_lt_of_ge e.ge),if_pos e]
    exact c
  · have h : 1/m < profile n p := by
      rw [div_lt_iff₀ hm,mul_comm]
      exact (div_lt_iff₀ pos).mp g
    obtain ⟨i,j,l,hz⟩ := hi _ (one_div_pos.mpr hm) h
    have c := count_level hn hm (by rw [hz]; exact (finite_singleton _).insert _)
    rw [hz,ncard_pair l.ne] at c
    rw [if_neg (not_lt_of_ge g.le),if_neg g.ne']
    exact c

theorem threshold_formula (n : ℕ) (hn : 3 ≤ n) :
    ∃ p ∈ Ioo (0:ℝ) (apothem n), 0 < profile n p ∧
      IsMaxOn (profile n) (Icc 0 (apothem n)) p ∧
      (∀ r ∈ Icc (0:ℝ) (apothem n), profile n r = profile n p → r = p) ∧
      phases n (1/profile n p) := by
  obtain ⟨p,hp,pos,peak⟩ := peak_exists hn
  refine ⟨p,hp,pos,peak,?_,at_peak hn hp pos peak⟩
  intro r hr e
  have ha := ap_range hn
  have hl : 0 < r := by
    rcases hr.1.eq_or_lt with h|h
    · rw [← h,prof_zero] at e; exact False.elim (pos.ne e)
    exact h
  have hu : r < apothem n := by
    apply lt_of_not_ge
    intro bad
    have ng := prof_nonpos hn bad (hr.2.trans_lt ha.2)
    rw [e] at ng
    exact (not_le_of_gt pos) ng
  have l : r ∈ level n (profile n p) := ⟨⟨hl,hu⟩,e⟩
  rw [(level_shapes hn hp pos peak).2.1] at l
  exact l

/-- Unique positive threshold, counting distinct critical points including equality. -/
theorem bifurcation (n : ℕ) (hn : 3 ≤ n) :
    ∃! M : ℝ, 0 < M ∧ ∀ m : ℝ, 0 < m → (critical n m).Finite ∧
      (critical n m).ncard = if m < M then 3*n else if m = M then 4*n else 5*n := by
  obtain ⟨p,_,_,_,_,h⟩ := threshold_formula n hn
  refine ⟨1/profile n p,h,?_⟩
  intro M hM
  have a := (hM.2 M hM.1).2
  have b := (h.2 M hM.1).2
  rw [if_neg (lt_irrefl M),if_pos rfl] at a
  by_contra ne
  rw [a,if_neg ne] at b
  split at b <;> omega

theorem large_mass_corollary (n : ℕ) (hn : 3 ≤ n) :
    ∃ M : ℝ, 0 < M ∧ ∀ m : ℝ, M < m →
      (critical n m).Finite ∧ (critical n m).ncard = 5 * n := by
  obtain ⟨M,⟨h,hc⟩,_⟩ := bifurcation n hn
  refine ⟨M,h,fun m hm => ?_⟩
  have t := hc m (h.trans hm)
  rw [if_neg (not_lt_of_ge hm.le),if_neg hm.ne'] at t
  exact t

end RingCount
