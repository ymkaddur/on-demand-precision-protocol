import Mathlib

/-! Uniform error of two normalized scalar summaries under the same appended mass and mark. -/
namespace ContinuationEnvelope

noncomputable def read (z n s u : ℝ) : ℝ := (n + s*u)/(z+s)

def offset (z n w m : ℝ) : ℝ := n*w-m*z

def slope (z n w m u : ℝ) : ℝ := n-m+(w-z)*u

/-- Nonnegativity of a scalar quadratic on the positive half-line, expressed by two coefficients. -/
def HalfTest (a b c : ℝ) : Prop := 0 ≤ c ∧ (0 ≤ b ∨ b^2 ≤ 4*a*c)

theorem halfTest_iff {a b c : ℝ} (ha : 0 < a) :
    HalfTest a b c ↔ ∀ s : ℝ, 0 ≤ s → 0 ≤ a*s^2 + b*s + c := by
  constructor
  · rintro ⟨hc, h | h⟩ s hs
    · positivity
    · by_contra! bad
      have neg := mul_neg_of_pos_of_neg (show 0 < 4*a by positivity) bad
      nlinarith only [neg,h,sq_nonneg (2*a*s+b)]
  · intro all
    have hc : 0 ≤ c := by simpa using all 0 (le_refl _)
    refine ⟨hc, ?_⟩
    by_cases hb : 0 ≤ b
    · exact Or.inl hb
    · right
      have h2 : 0 < 2*a := by positivity
      let x := -b/(2*a)
      have h := all x (div_nonneg (by linarith) h2.le)
      have hx : 2*a*x+b=0 := by dsimp [x]; field_simp; ring
      have eqn : 4*a*(a*x^2+b*x+c) = (2*a*x+b)^2 + 4*a*c-b^2 := by ring
      rw [hx] at eqn
      nlinarith only [eqn,mul_nonneg (show (0:ℝ) ≤ 4*a by positivity) h]

theorem difference {z n w m s u : ℝ} (hz : 0 < z) (hw : 0 < w) (hs : 0 ≤ s) :
    (read z n s u - read w m s u)*((z+s)*(w+s)) = offset z n w m + s*slope z n w m u := by
  have hz' : 0 < z+s := by linarith
  have hw' : 0 < w+s := by linarith
  unfold read offset slope
  field_simp [ne_of_gt hz', ne_of_gt hw']
  ring

def Endpoint (e z n w m u : ℝ) : Prop :=
  HalfTest e (e*(z+w)-slope z n w m u) (e*z*w-offset z n w m) ∧
  HalfTest e (e*(z+w)+slope z n w m u) (e*z*w+offset z n w m)

theorem endpoint_iff {e z n w m u : ℝ} (he : 0 < e) (hz : 0 < z) (hw : 0 < w) :
    Endpoint e z n w m u ↔ ∀ s : ℝ, 0 ≤ s → |read z n s u - read w m s u| ≤ e := by
  unfold Endpoint
  rw [halfTest_iff he, halfTest_iff he]
  constructor
  · rintro ⟨hp, hn⟩ s hs
    have den : 0 < (z+s)*(w+s) := mul_pos (by linarith) (by linarith)
    have h := difference (n:=n) (m:=m) (u:=u) hz hw hs
    have p := hp s hs
    have q := hn s hs
    apply abs_le.mpr
    constructor
    · apply (le_of_mul_le_mul_right _ den)
      nlinarith only [h,q]
    · apply (le_of_mul_le_mul_right _ den)
      nlinarith only [h,p]
  · intro h
    constructor <;> intro s hs
    · have den : 0 ≤ (z+s)*(w+s) := mul_nonneg (by linarith) (by linarith)
      have t := mul_le_mul_of_nonneg_right (abs_le.mp (h s hs)).2 den
      nlinarith only [difference (n:=n) (m:=m) (u:=u) hz hw hs,t]
    · have den : 0 ≤ (z+s)*(w+s) := mul_nonneg (by linarith) (by linarith)
      have t := mul_le_mul_of_nonneg_right (abs_le.mp (h s hs)).1 den
      nlinarith only [difference (n:=n) (m:=m) (u:=u) hz hw hs,t]

/-- For a given nonnegative mass, the signed normalized difference is affine in the mark. -/
theorem interpolate (z n w m s a b t : ℝ) :
    read z n s ((1-t)*a+t*b) - read w m s ((1-t)*a+t*b) =
    (1-t)*(read z n s a-read w m s a)+t*(read z n s b-read w m s b) := by
  unfold read
  simp only [div_eq_mul_inv]
  ring

/-- Four coefficient tests decide all appended masses and every mark in this closed interval. -/
theorem uniform_iff {e z n w m a b : ℝ} (he : 0 < e) (hz : 0 < z) (hw : 0 < w) (hab : a ≤ b) :
    (∀ s : ℝ, 0 ≤ s → ∀ u ∈ Set.Icc a b, |read z n s u-read w m s u| ≤ e) ↔
    Endpoint e z n w m a ∧ Endpoint e z n w m b := by
  rw [endpoint_iff he hz hw, endpoint_iff he hz hw]
  constructor
  · intro h
    exact ⟨fun s hs => h s hs a ⟨le_rfl,hab⟩,fun s hs => h s hs b ⟨hab,le_rfl⟩⟩
  · rintro ⟨ha,hb⟩ s hs u ⟨hau,hub⟩
    rcases eq_or_lt_of_le hab with heq | hlt
    · have : u=a := by linarith
      simpa only [this] using ha s hs
    · let t := (u-a)/(b-a)
      have d : 0 < b-a := by linarith
      have t0 : 0 ≤ t := div_nonneg (by linarith) d.le
      have t1 : t ≤ 1 := (div_le_one d).mpr (by linarith)
      have coef : u = (1-t)*a+t*b := by
        dsimp [t]
        field_simp [ne_of_gt d]
        ring
      rw [coef,interpolate]
      calc
        _ ≤ |(1-t)*(read z n s a-read w m s a)|+|t*(read z n s b-read w m s b)| := abs_add_le _ _
        _ = (1-t)*|read z n s a-read w m s a|+t*|read z n s b-read w m s b| := by
          rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr t1),abs_of_nonneg t0]
        _ ≤ (1-t)*e+t*e := add_le_add (mul_le_mul_of_nonneg_left (ha s hs) (by linarith))
          (mul_le_mul_of_nonneg_left (hb s hs) t0)
        _ = e := by ring

theorem zero_tolerance {z n w m a b : ℝ} (hz : 0 < z) (hw : 0 < w) (hab : a < b) :
    (∀ s : ℝ, 0 ≤ s → ∀ u ∈ Set.Icc a b, read z n s u = read w m s u) ↔ z=w ∧ n=m := by
  constructor
  · intro all
    have A := difference (n:=n) (m:=m) (u:=a) hz hw (s:=1) (by norm_num)
    have B := difference (n:=n) (m:=m) (u:=b) hz hw (s:=1) (by norm_num)
    rw [all 1 (by norm_num) a ⟨le_rfl,hab.le⟩,sub_self,zero_mul] at A
    rw [all 1 (by norm_num) b ⟨hab.le,le_rfl⟩,sub_self,zero_mul] at B
    unfold offset slope at A B
    have h : (w-z)*(b-a)=0 := by nlinarith only [A,B]
    have zw : z=w := by rcases mul_eq_zero.mp h with hwz|hba <;> linarith
    subst w
    have A0 := difference (n:=n) (m:=m) (u:=a) hz hz (s:=0) le_rfl
    rw [all 0 le_rfl a ⟨le_rfl,hab.le⟩,sub_self,zero_mul] at A0
    simp only [offset,zero_mul,add_zero] at A0
    have eq : (n-m)*z=0 := by nlinarith only [A0]
    exact ⟨rfl, by rcases mul_eq_zero.mp eq with t|t <;> linarith⟩
  · rintro ⟨rfl,rfl⟩ s hs u hu
    rfl

theorem present_read_is_insufficient :
    read 1 0 0 0 = read 4 0 0 0 ∧ read 1 0 2 1 - read 4 0 2 1 = 1/3 := by
  norm_num [read]

/-- The largest scale sensitivity occurs at the geometric mean of the two positive masses. -/
theorem scale_sensitivity {p r s : ℝ} (hp : 0 < p) (hr : 0 < r) (hs : 0 ≤ s) :
    s / ((p^2+s)*(r^2+s)) ≤ 1 / (p+r)^2 := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [sq_nonneg (s-p*r)]

theorem scale_attained {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    p*r / ((p^2+p*r)*(r^2+p*r)) = 1 / (p+r)^2 := by
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  ring

/-- A centered error and a normalized mass error contribute separately after every common append. -/
theorem centered_transport {p r n y s u : ℝ} (hp : 0 < p) (hr : 0 < r) (hs : 0 ≤ s) :
    read (p^2) n s u - read (r^2) (r^2*y) s u =
    (n-y*p^2)/(p^2+s) + (y-u)*(p^2-r^2)*s/((p^2+s)*(r^2+s)) := by
  have h₁ : p^2+s ≠ 0 := by positivity
  have h₂ : r^2+s ≠ 0 := by positivity
  unfold read
  field_simp
  ring

end ContinuationEnvelope
