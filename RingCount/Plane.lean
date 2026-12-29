import RingCount.Rays

noncomputable section
open Real Polygon Finset
namespace RingCount

abbrev E := ℝ × ℝ
def polar (θ r : ℝ) : E := (r*cos θ, r*sin θ)
def source (n j : ℕ) := polar (angle n j) 1
def ds (q p : E) : ℝ := (p.1-q.1)^2 + (p.2-q.2)^2
def kernel (q p : E) := 1 / √(ds q p)
def potential (n : ℕ) (m : ℝ) (p : E) :=
  (1/2:ℝ) * ds 0 p + kernel 0 p + m * ∑ j ∈ range n, kernel (source n j) p

def regular (n : ℕ) (p : E) := p ≠ 0 ∧ ∀ j < n, p ≠ source n j
def critical (n : ℕ) (m : ℝ) : Set E :=
  {p | regular n p ∧ HasFDerivAt (potential n m) (0 : E →L[ℝ] ℝ) p}

def proj (q p : E) : E →L[ℝ] ℝ :=
  (p.1-q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (p.2-q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma proj_apply (q p v : E) :
    proj q p v = (p.1-q.1)*v.1 + (p.2-q.2)*v.2 := rfl

lemma ds_pos {q p : E} (h : p ≠ q) : 0 < ds q p := by
  by_contra! bad
  unfold ds at bad
  apply h
  exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (p.2-q.2)])))
    (sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (p.1-q.1)])))

lemma ds_grad (q p : E) : HasFDerivAt (ds q) ((2:ℝ) • proj q p) p := by
  have sq (l : E →L[ℝ] ℝ) (b : ℝ) :
      HasFDerivAt (fun x => (l x-b)^2) ((2*(l p-b)) • l) p := by
    have d := ((hasDerivAt_id' (l p-b)).pow 2).comp_hasFDerivAt p (l.hasFDerivAt.sub_const b)
    simpa [Function.comp_def] using d
  unfold proj
  rw [smul_add,smul_smul,smul_smul]
  exact (sq (ContinuousLinearMap.fst ℝ ℝ ℝ) q.1).add (sq (ContinuousLinearMap.snd ℝ ℝ ℝ) q.2)

def force (q p : E) := (-1 / (ds q p * √(ds q p))) • proj q p

lemma kernel_grad {q p : E} (hne : p ≠ q) : HasFDerivAt (kernel q) (force q p) p := by
  have hd := ds_pos hne
  have hs := sqrt_pos.mpr hd
  have g := ((hasDerivAt_const (ds q p) (1:ℝ)).div (Real.hasDerivAt_sqrt hd.ne') hs.ne').comp_hasFDerivAt
    p (ds_grad q p)
  rw [smul_smul] at g
  unfold force
  convert g using 2
  simp only [zero_mul,one_mul,zero_sub,sq_sqrt hd.le]
  field_simp
  ring

def grad (n : ℕ) (m : ℝ) (p : E) := proj 0 p + force 0 p +
    m • ∑ j ∈ range n, force (source n j) p

lemma gradient {n : ℕ} {p : E} (m : ℝ) (h : regular n p) :
    HasFDerivAt (potential n m) (grad n m p) p := by
  have d := (ds_grad 0 p).const_mul (1/2:ℝ)
  rw [smul_smul,show (1/2:ℝ)*2=1 by norm_num, one_smul] at d
  have s : HasFDerivAt (fun x => ∑ j ∈ range n, kernel (source n j) x)
      (∑ j ∈ range n, force (source n j) p) p :=
    HasFDerivAt.sum fun j hj => kernel_grad (h.2 j (mem_range.mp hj))
  exact (d.add (kernel_grad h.1)).add (s.const_mul m)

lemma ds_zero (θ r : ℝ) : ds 0 (polar θ r) = r^2 := by
  simp [ds,polar,mul_pow,← mul_add,cos_sq_add_sin_sq]

lemma ds_source (n j : ℕ) (θ r : ℝ) : ds (source n j) (polar θ r) = D n θ r j := by
  simpa [ds,source,polar,distSq,vertex,ray] using ray_distSq n θ r j

def er (θ : ℝ) : E := (cos θ,sin θ)
def et (θ : ℝ) : E := (-sin θ,cos θ)

lemma projs (n j : ℕ) (θ r : ℝ) :
    proj (source n j) (polar θ r) (er θ) = r - c n θ j ∧
    proj (source n j) (polar θ r) (et θ) = sin (θ-angle n j) := by
  simp only [proj_apply,source,polar,er,et,c,cos_sub,sin_sub]
  constructor
  · linear_combination r * cos_sq_add_sin_sq θ
  · ring

lemma components (n : ℕ) (m θ : ℝ) {r : ℝ} (hr : 0 < r) :
    grad n m (polar θ r) (er θ) = r - 1/r^2 + m * radial n θ r ∧
    grad n m (polar θ r) (et θ) = -m * angular n θ r := by
  have ar : proj 0 (polar θ r) (er θ) = r := by
    simp [proj_apply,polar,er,← mul_assoc,← pow_two,mul_assoc,← mul_add,cos_sq_add_sin_sq]
  have atg : proj 0 (polar θ r) (et θ) = 0 := by
    simp [proj_apply,polar,et]; ring
  have fr (j : ℕ) : force (source n j) (polar θ r) (er θ) =
      (c n θ j-r)/(D n θ r j * √(D n θ r j)) := by
    rw [force,ContinuousLinearMap.smul_apply,smul_eq_mul,(projs n j θ r).1,ds_source]
    simp only [div_eq_mul_inv]
    ring
  have ft (j : ℕ) : force (source n j) (polar θ r) (et θ) =
      -(sin (θ-angle n j)/(D n θ r j * √(D n θ r j))) := by
    rw [force,ContinuousLinearMap.smul_apply,smul_eq_mul,(projs n j θ r).2,ds_source]
    simp only [div_eq_mul_inv]
    ring
  simp only [grad,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.sum_apply,fr,ft,ar,atg,Finset.sum_neg_distrib,radial,angular]
  simp only [force,ContinuousLinearMap.smul_apply,smul_eq_mul,ar,atg,ds_zero,sqrt_sq hr.le]
  constructor
  · congr 1
    field_simp
    ring
  · ring

lemma basis_zero (L : E →L[ℝ] ℝ) (θ : ℝ) : L = 0 ↔ L (er θ) = 0 ∧ L (et θ) = 0 := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  rintro ⟨h,k⟩
  apply ContinuousLinearMap.ext
  intro v
  have e : v = (v.1*cos θ+v.2*sin θ) • er θ + (v.2*cos θ-v.1*sin θ) • et θ := by
    ext <;> simp only [er,et,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    · linear_combination -v.1 * cos_sq_add_sin_sq θ
    · linear_combination -v.2 * cos_sq_add_sin_sq θ
  change L v = 0
  rw [e,map_add,map_smul,map_smul,h,k,smul_zero,smul_zero,zero_add]

end RingCount
