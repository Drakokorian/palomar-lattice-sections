module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Max

@[expose] public section

section
/-! Real space with its ordinary integer coordinate lattice. The sixteen
corners generate the body, via interpolation one coordinate at a time. -/
noncomputable section
namespace Sections
open Set
abbrev E := (ℝ × ℝ) × (ℝ × ℝ)
def integral (x : ℝ) : Prop := ∃ i : ℤ, (i:ℝ)=x
def lattice (p : E) : Prop :=
  integral p.1.1 ∧ integral p.1.2 ∧ integral p.2.1 ∧ integral p.2.2
def region (k : ℝ) : Set E := {p |
  p.2.2 ∈ Icc 0 k ∧ p.1.1 ∈ Icc 0 (3*k+p.2.2) ∧
  p.1.2 ∈ Icc 0 (4*k+p.2.2) ∧ p.2.1 ∈ Icc 0 (2*k-p.2.2)}
def body := region 1
def dilation (P : Set E) (k : ℕ) : Set E := (fun x => (k:ℝ) • x) '' P

theorem dilation_eq (k : ℕ) (hk : 0<k) : dilation body k = region k := by
  have hp : (0:ℝ)<k := by exact_mod_cast hk
  ext p
  constructor
  · rintro ⟨⟨⟨x,y⟩,z,t⟩,h,rfl⟩
    simp only [body,region,mem_setOf_eq,mem_Icc,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at h ⊢
    obtain ⟨⟨ht,ht'⟩,⟨hx,hx'⟩,⟨hy,hy'⟩,hz,hz'⟩ := h
    exact ⟨⟨by positivity,by nlinarith⟩,⟨by positivity,by nlinarith⟩,
      ⟨by positivity,by nlinarith⟩,by positivity,by nlinarith⟩
  · rcases p with ⟨⟨x,y⟩,z,t⟩
    intro h
    refine ⟨((x/k,y/k),z/k,t/k),?_,?_⟩
    · simp only [body,region,mem_setOf_eq,mem_Icc] at h ⊢
      obtain ⟨⟨ht,ht'⟩,⟨hx,hx'⟩,⟨hy,hy'⟩,hz,hz'⟩ := h
      refine ⟨⟨div_nonneg ht hp.le,(div_le_one hp).mpr ht'⟩,
        ⟨div_nonneg hx hp.le,?_⟩,⟨div_nonneg hy hp.le,?_⟩,div_nonneg hz hp.le,?_⟩
      all_goals rw [div_le_iff₀ hp] <;> simp only [add_mul,sub_mul,div_mul_cancel₀ _ hp.ne',mul_one] <;> assumption
    · ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
        rw [mul_comm,div_mul_cancel₀ _ hp.ne']

def chart (x y z t : ℝ) : E := ((x*(3+t),y*(4+t)),z*(2-t),t)
def bit (i : Bool) : ℝ := if i then 1 else 0
def corners : Set E := Set.range fun b : (Bool × Bool) × (Bool × Bool) =>
  chart (bit b.1.1) (bit b.1.2) (bit b.2.1) (bit b.2.2)

theorem corner_integral : ∀ p ∈ corners, lattice p := by
  rintro _ ⟨⟨⟨a,b⟩,c,d⟩,rfl⟩
  let v (i : Bool) : ℤ := if i then 1 else 0
  have hv (i : Bool) : (v i:ℝ)=bit i := by cases i <;> simp [v,bit]
  refine ⟨⟨v a*(3+v d),?_⟩,⟨v b*(4+v d),?_⟩,⟨v c*(2-v d),?_⟩,v d,?_⟩ <;>
    simp [chart,hv]

theorem corner_subset : corners ⊆ body := by
  rintro _ ⟨⟨⟨a,b⟩,c,d⟩,rfl⟩
  have h (i : Bool) : bit i ∈ Icc (0:ℝ) 1 := by cases i <;> simp [bit]
  have bounded (i : Bool) {r : ℝ} (hr : 0≤r) : bit i*r ∈ Icc (0:ℝ) r :=
    ⟨mul_nonneg (h i).1 hr,mul_le_of_le_one_left hr (h i).2⟩
  have hd := h d
  simp only [body,region,mem_setOf_eq,chart,mul_one]
  exact ⟨hd,bounded a (by linarith [hd.1]),bounded b (by linarith [hd.1]),
    bounded c (by linarith [hd.2])⟩

theorem body_convex : Convex ℝ body := by
  rintro ⟨⟨x,y⟩,z,t⟩ h ⟨⟨u,v⟩,w,s⟩ g a b ha hb hab
  simp only [body,region,mem_setOf_eq,mem_Icc,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_add,Prod.snd_add,smul_eq_mul,mul_one] at h g ⊢
  obtain ⟨⟨ht,ht'⟩,⟨hx,hx'⟩,⟨hy,hy'⟩,hz,hz'⟩ := h
  obtain ⟨⟨hs,hs'⟩,⟨hu,hu'⟩,⟨hv,hv'⟩,hw,hw'⟩ := g
  exact ⟨⟨by positivity,by nlinarith⟩,⟨by positivity,by nlinarith⟩,
    ⟨by positivity,by nlinarith⟩,by positivity,by nlinarith⟩

theorem interp (f : ℝ → E) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (eq : (1-u) • f 0 + u • f 1 = f u)
    (hf : ∀ b : Bool, f (bit b) ∈ convexHull ℝ corners) :
    f u ∈ convexHull ℝ corners := by
  rw [←eq]
  exact convex_convexHull ℝ corners (hf false) (hf true) (sub_nonneg.mpr hu.2) hu.1
    (by ring)

theorem chart_mem {x y z t : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    chart x y z t ∈ convexHull ℝ corners := by
  apply interp (fun s => chart x y z s) ht
  · ext <;> simp [chart] <;> ring
  intro d
  apply interp (fun s => chart s y z (bit d)) hx
  · ext <;> simp [chart] <;> ring
  intro a
  apply interp (fun s => chart (bit a) s z (bit d)) hy
  · ext <;> simp [chart] <;> ring
  intro b
  apply interp (fun s => chart (bit a) (bit b) s (bit d)) hz
  · ext <;> simp [chart] <;> ring
  intro c
  exact subset_convexHull ℝ corners ⟨((a,b),c,d),rfl⟩

theorem body_hull : body = convexHull ℝ corners := by
  apply Set.Subset.antisymm _ (convexHull_min corner_subset body_convex)
  rintro ⟨⟨x,y⟩,z,t⟩ h
  simp only [body,region,mem_setOf_eq,mul_one] at h
  obtain ⟨ht,hx,hy,hz⟩ := h
  have px : 0<3+t := by linarith [ht.1]
  have py : 0<4+t := by linarith [ht.1]
  have pz : 0<2-t := by linarith [ht.2]
  have H {v w : ℝ} (hu : v ∈ Icc (0:ℝ) w) (hw : 0<w) : v/w ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hu.1 hw.le, (div_le_one hw).mpr hu.2⟩
  have hh := chart_mem (H hx px) (H hy py) (H hz pz) ht
  simpa only [chart,div_mul_cancel₀ _ px.ne',div_mul_cancel₀ _ py.ne',
    div_mul_cancel₀ _ pz.ne'] using hh
end Sections
end
end

section
/-! No chosen system of normal vectors. Work with the direction submodule
of an arbitrary affine subspace over the reals. -/
noncomputable section
namespace Sections
open Set Module
abbrev Plane := AffineSubspace ℝ E
def rank (A : Plane) := finrank ℝ A.direction
def dimension (S : Set E) := rank (affineSpan ℝ S)
def ex : E := ((1,0),0,0)
def ey : E := ((0,1),0,0)
def ez : E := ((0,0),1,0)
def base (t : ℝ) : E := ((0,0),0,t)
def include3 : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] E where
  toFun p := (p.1,p.2,0)
  map_add' p q := by ext <;> simp
  map_smul' r p := by ext <;> simp
def floorSpace := LinearMap.range include3
def level (t : ℝ) : Plane := AffineSubspace.mk' (base t) floorSpace
def cut (P : Set E) (k : ℕ) (A : Plane) : Set E := dilation P k ∩ ↑A
def slice (k j : ℕ) := cut body k (level j)

theorem floor_mem (p : E) : p ∈ floorSpace ↔ p.2.2=0 := by
  constructor
  · rintro ⟨q,rfl⟩; rfl
  · intro h
    exact ⟨(p.1,p.2.1),by ext <;> simp [include3,h]⟩

theorem level_mem {p : E} {t : ℝ} : p ∈ level t ↔ p.2.2=t := by
  rw [level,AffineSubspace.mem_mk',floor_mem,vsub_eq_sub]
  simp [base,sub_eq_zero]

theorem floor_rank : finrank ℝ floorSpace = 3 := by
  have hi : Function.Injective include3 := by
    rintro ⟨a,b⟩ ⟨u,v⟩ h
    simpa [include3] using h
  rw [floorSpace,LinearMap.finrank_range_of_inj hi]
  simp [finrank_prod]

theorem level_rank (t : ℝ) : rank (level t) = 3 := by
  rw [rank,level,AffineSubspace.direction_mk',floor_rank]

theorem floor_le {D : Submodule ℝ E}
    (hx : ex ∈ D) (hy : ey ∈ D) (hz : ez ∈ D) : floorSpace ≤ D := by
  rintro ⟨⟨x,y⟩,z,t⟩ h
  have ht : t=0 := (floor_mem _).mp h
  subst t
  have he : x • ex + y • ey + z • ez = ((x,y),z,0) := by ext <;> simp [ex,ey,ez]
  rw [←he]
  exact D.add_mem (D.add_mem (D.smul_mem x hx) (D.smul_mem y hy)) (D.smul_mem z hz)

theorem diff_mem {S : Set E} {p v : E} (hp : p ∈ S) (hv : v+p ∈ S) :
    v ∈ (affineSpan ℝ S).direction := by
  have h := AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hv) (mem_affineSpan ℝ hp)
  simpa only [vsub_eq_sub,add_sub_cancel_right] using h

theorem dimension_body : dimension body=4 := by
  let D := (affineSpan ℝ body).direction
  have h0 : (0:E) ∈ body := by norm_num [body,region]
  have hx : ex ∈ D := diff_mem h0 (by norm_num [ex,body,region])
  have hy : ey ∈ D := diff_mem h0 (by norm_num [ey,body,region])
  have hz : ez ∈ D := diff_mem h0 (by norm_num [ez,body,region])
  have ht : base 1 ∈ D := diff_mem h0 (by norm_num [base,body,region])
  have he : D=⊤ := by
    apply top_unique
    rintro ⟨⟨x,y⟩,z,t⟩ _
    have ha : ((x,y),z,(0:ℝ)) ∈ D := floor_le hx hy hz ((floor_mem _).mpr rfl)
    have eq : ((x,y),z,(0:ℝ))+t • base 1 = ((x,y),z,t) := by ext <;> simp [base]
    rw [←eq]; exact D.add_mem ha (D.smul_mem t ht)
  change finrank ℝ D=4
  rw [he]
  simp [E,finrank_prod]

theorem slice_mem {k j : ℕ} (hk : 2≤k) (hj : j≤k) {p : E} :
    p ∈ slice k j ↔ p.2.2=(j:ℝ) ∧ p.1.1 ∈ Icc 0 (3*(k:ℝ)+j) ∧
    p.1.2 ∈ Icc 0 (4*(k:ℝ)+j) ∧ p.2.1 ∈ Icc 0 (2*(k:ℝ)-j) := by
  rw [slice,cut,dilation_eq _ (by omega),mem_inter_iff]
  change p ∈ region k ∧ p ∈ level j ↔ _
  rw [level_mem]
  by_cases h : p.2.2=(j:ℝ)
  · have hh : (j:ℝ) ≤ k := by exact_mod_cast hj
    simp [region,h,hh]
  · simp [h]

theorem base_mem {k j : ℕ} (hk : 2≤k) (hj : j≤k) : base j ∈ slice k j := by
  rw [slice_mem hk hj]
  have hh : (j:ℝ) ≤ k := by exact_mod_cast hj
  have h0 : (0:ℝ) ≤ k := by positivity
  have h1 : (0:ℝ) ≤ j := by positivity
  change (j:ℝ)=j ∧ (0:ℝ) ∈ Icc 0 (3*(k:ℝ)+j) ∧ (0:ℝ) ∈ Icc 0 (4*(k:ℝ)+j) ∧ (0:ℝ) ∈ Icc 0 (2*(k:ℝ)-j)
  exact ⟨rfl,⟨le_rfl,by linarith⟩,⟨le_rfl,by linarith⟩,le_rfl,by linarith⟩

theorem slice_dimension {k j : ℕ} (hk : 2≤k) (hj : j≤k) : dimension (slice k j)=3 := by
  have h : affineSpan ℝ (slice k j) ≤ level j := affineSpan_le.mpr fun _ hp => hp.2
  have h1 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (j:ℝ) ≤ k := by exact_mod_cast hj
  have h3 : 0 ≤ (j:ℝ) := by positivity
  have he : (affineSpan ℝ (slice k j)).direction = floorSpace := by
    apply le_antisymm
    · simpa only [level,AffineSubspace.direction_mk'] using AffineSubspace.direction_le h
    apply floor_le
    all_goals apply diff_mem (base_mem hk hj)
    all_goals rw [slice_mem hk hj]
    all_goals simp [ex,ey,ez,base] <;> constructor <;> try constructor
    all_goals linarith
  rw [dimension,rank,he,floor_rank]

theorem horizontal {A : Plane} (hr : rank A=3)
    (hx : ex ∈ A.direction) (hy : ey ∈ A.direction) (hz : ez ∈ A.direction)
    {p : E} (hp : p ∈ A) : A=level p.2.2 := by
  have hd : floorSpace=A.direction :=
    Submodule.eq_of_le_of_finrank_le (floor_le hx hy hz) (by change rank A ≤ _; rw [hr,floor_rank])
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
  · rw [level,AffineSubspace.direction_mk',hd]
  · exact ⟨p,hp⟩
  intro q hq
  have h := AffineSubspace.vsub_mem_direction hq hp
  rw [←hd,floor_mem,vsub_eq_sub] at h
  exact level_mem.mpr (sub_eq_zero.mp h)
end Sections
end
end

section
/-! The integer tie locus, with the squared Pell step already expanded.
The gap lemma uses the determinant of two norm-81 solutions. -/
namespace Sections
open Set Finset
def Tie (k : ℕ) : Prop :=
  ∃ j : ℕ, j < k ∧ (10*(k:ℤ)+6*j+5)^2=124*(k:ℤ)^2+88*k+13

theorem seed : Tie 1 := ⟨0, by decide, by norm_num⟩

theorem next_tie {k : ℕ} (ht : Tie k) : ∃ l, k < l ∧ Tie l := by
  obtain ⟨j,hj,h⟩ := ht
  refine ⟨2489760*j + 8770399*k + 3714438, by omega,
    471199*j + 1659840*k + 702975, by omega, ?_⟩
  push_cast
  linear_combination h

theorem many (N : ℕ) : ∃ k, N ≤ k ∧ Tie k := by
  induction N with
  | zero => exact ⟨1,by decide,seed⟩
  | succ N ih =>
    obtain ⟨k,hk,h⟩ := ih
    obtain ⟨l,hl,e⟩ := next_tie h
    exact ⟨l,by omega,e⟩

theorem norm_pair {k : ℕ} (h : Tie k) :
    ∃ v : ℤ, (k:ℤ) < v ∧ (62*(k:ℤ)+22)^2-31*v^2=81 := by
  obtain ⟨j,hj,he⟩ := h
  exact ⟨10*k+6*j+5, by omega, by linear_combination -31*he⟩

theorem separated {w x v y : ℤ} (hw : 0<w) (hx : w<x) (hv : 0<v) (hy : 0<y)
    (h : w^2-31*v^2=81) (g : x^2-31*y^2=81) : 31*v ≤ 81*(x-w) := by
  have hxy : v<y := by
    by_contra! hle
    nlinarith [mul_pos (sub_pos.mpr hx) (show 0<x+w by omega),
      mul_nonneg (sub_nonneg.mpr hle) (show 0≤v+y by omega)]
  have he : 31*(w*y-x*v)*(w*y+x*v)=81*(x-w)*(x+w) := by
    linear_combination x^2*h - w^2*g
  have xp : 0<x := by omega
  have dp : 0<x-w := by omega
  have hp : 0 < w*y-x*v := by
    by_contra! hh
    have hu := mul_nonpos_of_nonpos_of_nonneg hh (show 0≤w*y+x*v by positivity)
    have hz : 0<81*(x-w)*(x+w) := by positivity
    linarith
  have hb : (x+w)*v ≤ w*y+x*v := by nlinarith
  have hc := mul_le_mul_of_nonneg_right (show 1≤w*y-x*v by omega)
    (show 0≤w*y+x*v by positivity)
  apply le_of_mul_le_mul_right _ (show 0<x+w by omega)
  nlinarith only [he,hb,hc]

theorem no_repeat {k L : ℕ} (hl : 0<L) (hk : 162*L ≤ k) (ht : Tie k) :
    ¬Tie (k+L) := by
  intro hu
  obtain ⟨v,hv,h⟩ := norm_pair ht
  obtain ⟨y,hy,g⟩ := norm_pair hu
  have := separated (by omega) (by omega) (by omega) (by omega) h g
  omega

/-- Arbitrary degree and real coefficients. In particular this covers rational
quasi-polynomials of the conjectured degree one. -/
def EventuallyQP (D : ℕ → ℕ) : Prop :=
  ∃ L N : ℕ, 0<L ∧ ∃ f : ℕ → Polynomial ℝ, ∀ k ≥ N, (D k:ℝ) = (f (k%L)).eval (k:ℝ)

theorem no_quasi {D : ℕ → ℕ}
    (one : ∀ k, 2≤k → ¬Tie k → D k=1) (two : ∀ k, 2≤k → Tie k → D k=2) :
    ¬ EventuallyQP D := by
  rintro ⟨L,N,hL,f,hf⟩
  obtain ⟨k,hk,ht⟩ := many (N+162*L+2)
  let p := f (k%L)
  have he : (p-1)*(p-2)=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    let r : ℕ → ℝ := fun i => ((k+L*i:ℕ):ℝ)
    have hi : Function.Injective r := by
      intro i j h
      have hh : k+L*i=k+L*j := by exact_mod_cast (show ((k+L*i:ℕ):ℝ)=↑(k+L*j) from h)
      exact Nat.eq_of_mul_eq_mul_left hL (Nat.add_left_cancel hh)
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨i,rfl⟩
    have hu := hf (k+L*i) (by omega)
    rw [Nat.add_mul_mod_self_left] at hu
    change Polynomial.eval (r i) ((p-1)*(p-2))=0
    change (D (k+L*i):ℝ)=p.eval (r i) at hu
    by_cases h : Tie (k+L*i)
    · rw [two _ (by omega) h] at hu
      simp [←hu]
    · rw [one _ (by omega) h] at hu
      simp [←hu]
  have h1 := hf k (by omega)
  have h2 := hf (k+L) (by omega)
  rw [two k (by omega) ht] at h1
  rw [one _ (by omega) (no_repeat hL (by omega) ht),Nat.add_mod_right] at h2
  rcases mul_eq_zero.mp he with hj|hj
  · have hh : f (k%L)=1 := sub_eq_zero.mp hj
    norm_num [hh] at h1
  · have hh : f (k%L)=2 := sub_eq_zero.mp hj
    norm_num [hh] at h2
end Sections
end

section
/-! Global maximizers follow from strict decrease of the first differences.
No restriction to an asymptotic interior critical point is necessary. -/
namespace Sections
open Set

def score (k j : ℕ) : ℤ := (3*(k:ℤ)+j+1)*(4*(k:ℤ)+j+1)*(2*(k:ℤ)-j+1)
def delta (k j : ℕ) := score k (j+1)-score k j
def Peak (k j : ℕ) := j≤k ∧ ∀ i≤k, score k i ≤ score k j

theorem difference (k j : ℕ) : 12*delta k j =
    124*(k:ℤ)^2+88*k+13-(10*(k:ℤ)+6*j+5)^2 := by
  unfold delta score
  push_cast
  ring

theorem decreasing (k : ℕ) {i j : ℕ} (h : i<j) : delta k j < delta k i := by
  have hh : (10*(k:ℤ)+6*i+5)^2 < (10*(k:ℤ)+6*j+5)^2 := by
    apply pow_lt_pow_left₀ <;> omega
  linarith only [hh,difference k i,difference k j]

theorem tie_iff (k : ℕ) : Tie k ↔ ∃ j, j<k ∧ delta k j=0 := by
  unfold Tie
  apply exists_congr
  intro j
  exact and_congr_right fun _ => by constructor <;> intro h <;> linarith only [difference k j,h]

theorem has_peak (k : ℕ) : ∃ j, Peak k j := by
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image (Finset.range (k+1)) (score k)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  exact ⟨j,Nat.le_of_lt_succ (Finset.mem_range.mp hj),
    fun i hi => h i (Finset.mem_range.mpr (by omega))⟩

theorem two_peaks {k i j : ℕ} (hi : Peak k i) (hj : Peak k j) (h : i<j) :
    Tie k := by
  have hu := hj.1
  have h1 : delta k i ≤ 0 := sub_nonpos.mpr (hi.2 _ (by omega))
  have h2 : 0 ≤ delta k (j-1) := by
    unfold delta
    rw [Nat.sub_add_cancel (by omega : 1≤j)]
    exact sub_nonneg.mpr (hj.2 _ (by omega))
  have he : i=j-1 := by
    by_contra hn
    have := decreasing k (show i<j-1 by omega)
    omega
  exact (tie_iff k).mpr ⟨i,by omega,le_antisymm h1 (he.symm ▸ h2)⟩

theorem single {k : ℕ} (hn : ¬Tie k) : ∃ j, ∀ i, Peak k i ↔ i=j := by
  obtain ⟨j,hj⟩ := has_peak k
  refine ⟨j,fun i => ⟨fun hi => ?_,fun h => h.symm ▸ hj⟩⟩
  exact le_antisymm (le_of_not_gt fun h => hn (two_peaks hj hi h))
    (le_of_not_gt fun h => hn (two_peaks hi hj h))

theorem double {k : ℕ} (ht : Tie k) : ∃ j, ∀ i, Peak k i ↔ i=j ∨ i=j+1 := by
  obtain ⟨j,hj,hz⟩ := (tie_iff k).mp ht
  have side (i : ℕ) (hi : Peak k i) : i=j ∨ i=j+1 := by
    have hu := hi.1
    by_cases h : i<j
    · have h1 : delta k i ≤ 0 := sub_nonpos.mpr (hi.2 _ (by omega))
      have := decreasing k h
      omega
    by_cases g : j < i-1
    · have h2 : 0 ≤ delta k (i-1) := by
        unfold delta
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
        exact sub_nonneg.mpr (hi.2 _ (by omega))
      have := decreasing k g
      omega
    omega
  obtain ⟨m,hm⟩ := has_peak k
  have he : score k (j+1)=score k j := sub_eq_zero.mp hz
  have hu : score k m=score k j := by
    rcases side m hm with rfl|e
    · rfl
    · rw [e,he]
  refine ⟨j,fun i => ⟨side i,fun h => ⟨by omega,fun l hl => ?_⟩⟩⟩
  have := hm.2 l hl
  rcases h with hh|hh
  · rw [hh,←hu]; exact this
  · rw [hh,he,←hu]; exact this
end Sections
end

section
/-! Count literal integer points inside the real section. All counting
sets used for upper bounds are proved finite. -/
noncomputable section
namespace Sections
open Set
def points (S : Set E) : Set E := {p | p ∈ S ∧ lattice p}
def pop (S : Set E) := (points S).ncard
def seg (n : ℕ) : Set ℝ := (fun j : ℕ => (j:ℝ)) '' ↑(Finset.range (n+1))
def box (a b c : ℕ) (t : ℝ) : Set E :=
  (seg a ×ˢ seg b) ×ˢ (seg c ×ˢ {t})

theorem seg_iff {n : ℕ} {u : ℝ} :
    u ∈ seg n ↔ u ∈ Icc 0 (n:ℝ) ∧ integral u := by
  constructor
  · rintro ⟨j,hj,rfl⟩
    have hh : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact ⟨⟨by positivity,Nat.cast_le.mpr hh⟩,j,by simp⟩
  · rintro ⟨⟨hl,hu⟩,j,rfl⟩
    have hh : (0:ℤ) ≤ j := by exact_mod_cast hl
    have hj : j ≤ (n:ℤ) := by exact_mod_cast hu
    exact ⟨j.toNat,Finset.mem_range.mpr (by omega),by change (j.toNat:ℝ)=(j:ℝ); exact_mod_cast (Int.toNat_of_nonneg hh)⟩

theorem seg_card (n : ℕ) : (seg n).ncard=n+1 := by
  have hi : Function.Injective (fun j : ℕ => (j:ℝ)) := by
    intro i j h; exact_mod_cast (show (i:ℝ)=j from h)
  rw [seg,Set.InjOn.ncard_image hi.injOn,Set.ncard_coe_finset,Finset.card_range]

theorem seg_finite (n : ℕ) : (seg n).Finite :=
  (Finset.finite_toSet _).image _

theorem box_card (a b c : ℕ) (t : ℝ) :
    (box a b c t).ncard = (a+1)*(b+1)*(c+1) := by
  simp only [box,Set.ncard_prod,seg_card,ncard_singleton,mul_one]

theorem box_finite (a b c : ℕ) (t : ℝ) : (box a b c t).Finite :=
  ((seg_finite a).prod (seg_finite b)).prod ((seg_finite c).prod (finite_singleton t))

theorem slice_points {k j : ℕ} (hk : 2≤k) (hj : j≤k) :
    points (slice k j) = box (3*k+j) (4*k+j) (2*k-j) j := by
  ext p
  have ht : integral (j:ℝ) := ⟨j,by simp⟩
  simp only [points,mem_setOf_eq,slice_mem hk hj,box,mem_prod,mem_singleton_iff,
    seg_iff,lattice,Nat.cast_add,Nat.cast_sub (show j≤2*k by omega),
    Nat.cast_mul,Nat.cast_ofNat]
  constructor
  · rintro ⟨⟨h,a,b,c⟩,u,v,w,_⟩
    exact ⟨⟨⟨a,u⟩,b,v⟩,⟨c,w⟩,h⟩
  · rintro ⟨⟨⟨a,u⟩,b,v⟩,⟨c,w⟩,h⟩
    exact ⟨⟨h,a,b,c⟩,u,v,w,by rw [h]; exact ht⟩

theorem slice_score {k j : ℕ} (hk : 2≤k) (hj : j≤k) :
    (pop (slice k j):ℤ)=score k j := by
  rw [pop,slice_points hk hj,box_card]
  simp only [score,Nat.cast_add,Nat.cast_sub (show j≤2*k by omega),
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]

theorem grid_bounds {k : ℕ} (hk : 2≤k) {S : Set E} (hs : S ⊆ dilation body k)
    {p : E} (hp : p ∈ points S) :
    p.1.1 ∈ seg (4*k) ∧ p.1.2 ∈ seg (5*k) ∧ p.2.1 ∈ seg (2*k) ∧ p.2.2 ∈ seg k := by
  have h := hs hp.1
  rw [dilation_eq _ (by omega)] at h
  obtain ⟨ht,hx,hy,hz⟩ := h
  obtain ⟨ix,iy,iz,it⟩ := hp.2
  simp only [seg_iff,Nat.cast_mul,Nat.cast_ofNat]
  exact ⟨⟨⟨hx.1,by linarith [hx.2,ht.2]⟩,ix⟩,⟨⟨hy.1,by linarith [hy.2,ht.2]⟩,iy⟩,
    ⟨⟨hz.1,by linarith [hz.2,ht.1]⟩,iz⟩,ht,it⟩

theorem points_finite {k : ℕ} (hk : 2≤k) {S : Set E} (hs : S ⊆ dilation body k) :
    (points S).Finite := by
  apply (((seg_finite (4*k)).prod (seg_finite (5*k))).prod
    ((seg_finite (2*k)).prod (seg_finite k))).subset
  intro p hp
  obtain ⟨a,b,c,d⟩ := grid_bounds hk hs hp
  exact ⟨⟨a,b⟩,c,d⟩

theorem cap_lt {k : ℕ} (hk : 2≤k) :
    (4*k+1)*(5*k+1)*(k+1) < pop (slice k 0) := by
  rw [pop,slice_points hk (Nat.zero_le k),box_card]
  simp only [Nat.sub_zero,add_zero]
  have h : 0 < (4*k+1)*k*(k-1) := by
    have hp : 0<k-1 := by omega
    have : 0<k := by omega
    positivity
  have e : (3*k+1)*(4*k+1)*(2*k+1) =
      (4*k+1)*(5*k+1)*(k+1)+(4*k+1)*k*(k-1) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 2+l-1=1+l by omega]
    ring
  rw [e]
  omega
end Sections
end
end

section
/-! Project away one of the first three coordinates. A section at least as
populated as level zero must contain each coordinate direction. -/
noncomputable section
namespace Sections
open Set
theorem seg_mono {a b : ℕ} (h : a≤b) : seg a ⊆ seg b := by
  intro u hu
  obtain ⟨⟨hl,hr⟩,hi⟩ := seg_iff.mp hu
  exact seg_iff.mpr ⟨⟨hl,hr.trans (by exact_mod_cast h)⟩,hi⟩

theorem force_axis {k : ℕ} (hk : 2≤k) {A : Plane}
    (hbig : pop (slice k 0) ≤ pop (cut body k A))
    (v : E) (f : E → E)
    (hf : ∀ p ∈ points (cut body k A), f p ∈ box (4*k) (5*k) k 0)
    (hv : ∀ p q, f p=f q → ∃ r : ℝ, p-q=r • v) : v ∈ A.direction := by
  by_contra hn
  have inj : Set.InjOn f (points (cut body k A)) := by
    intro p hp q hq he
    obtain ⟨r,hr⟩ := hv p q he
    by_cases hz : r=0
    · exact sub_eq_zero.mp (by simpa [hz] using hr)
    have h : p-q ∈ A.direction := AffineSubspace.vsub_mem_direction hp.1.2 hq.1.2
    rw [hr] at h
    exact (hn (by simpa [smul_smul,hz] using A.direction.smul_mem r⁻¹ h)).elim
  have h := Set.ncard_le_ncard_of_injOn f hf inj (box_finite _ _ _ _)
  rw [box_card] at h
  exact (not_lt.mpr (hbig.trans h)) (cap_lt hk)

theorem large_horizontal {k : ℕ} (hk : 2≤k) {A : Plane} (hr : rank A=3)
    (hbig : pop (slice k 0) ≤ pop (cut body k A)) :
    ∃ j : ℕ, j≤k ∧ A=level j := by
  have sub : cut body k A ⊆ dilation body k := inter_subset_left
  have hx : ex ∈ A.direction := by
    apply force_axis hk hbig ex (fun p => ((p.2.1,p.1.2),p.2.2,0))
    · intro p hp
      obtain ⟨_,b,c,d⟩ := grid_bounds hk sub hp
      exact ⟨⟨seg_mono (by omega : 2*k ≤ 4*k) c,b⟩,d,rfl⟩
    · rintro ⟨⟨x,y⟩,z,t⟩ ⟨⟨u,v⟩,w,s⟩ he
      simp only [Prod.mk.injEq] at he
      refine ⟨x-u,?_⟩
      ext <;> simp [ex,he.1.1,he.1.2,he.2.1]
  have hy : ey ∈ A.direction := by
    apply force_axis hk hbig ey (fun p => ((p.1.1,p.2.1),p.2.2,0))
    · intro p hp
      obtain ⟨a,_,c,d⟩ := grid_bounds hk sub hp
      exact ⟨⟨a,seg_mono (by omega : 2*k ≤ 5*k) c⟩,d,rfl⟩
    · rintro ⟨⟨x,y⟩,z,t⟩ ⟨⟨u,v⟩,w,s⟩ he
      simp only [Prod.mk.injEq] at he
      refine ⟨y-v,?_⟩
      ext <;> simp [ey,he.1.1,he.1.2,he.2.1]
  have hz : ez ∈ A.direction := by
    apply force_axis hk hbig ez (fun p => ((p.1.1,p.1.2),p.2.2,0))
    · intro p hp
      obtain ⟨a,b,_,d⟩ := grid_bounds hk sub hp
      exact ⟨⟨a,b⟩,d,rfl⟩
    · rintro ⟨⟨x,y⟩,z,t⟩ ⟨⟨u,v⟩,w,s⟩ he
      simp only [Prod.mk.injEq] at he
      refine ⟨z-w,?_⟩
      ext <;> simp [ez,he.1.1,he.1.2,he.2.1]
  have hpos : 0 < (points (cut body k A)).ncard :=
    lt_of_le_of_lt (Nat.zero_le _) ((cap_lt hk).trans_le hbig)
  obtain ⟨p,hp⟩ := (Set.ncard_pos (points_finite hk sub)).mp hpos
  obtain ⟨j,hj,h⟩ := (grid_bounds hk sub hp).2.2.2
  exact ⟨j,Nat.le_of_lt_succ (Finset.mem_range.mp hj), by
    change (j:ℝ)=p.2.2 at h; rw [h]; exact horizontal hr hx hy hz hp.1.2⟩
end Sections
end
end

section
/-! Counterexample to Averkov, Brose, De Loera, Lopez-Campos and Torres,
arXiv:2508.20009v2, Conjecture 4.8, in dimensions (4,3).
The counting objects are sets of real points, not descriptions of planes.
Setting full to true also requires the intersection to have dimension three. -/
noncomputable section
namespace Sections
open Set

def LatticePolytope4 (P : Set E) : Prop :=
  dimension P=4 ∧ ∃ V : Set E, V.Finite ∧ (∀ p ∈ V, lattice p) ∧ P=convexHull ℝ V

def Section3 (full : Bool) (P : Set E) (k : ℕ) (S : Set E) : Prop :=
  (∃ A : Plane, rank A=3 ∧ S=cut P k A) ∧ (full=true → dimension S=3)

def maximizers (full : Bool) (P : Set E) (k : ℕ) : Set (Set E) :=
  {S | Section3 full P k S ∧ ∀ T, Section3 full P k T → pop T ≤ pop S}

def LD (full : Bool) (P : Set E) (k : ℕ) : ℕ := (maximizers full P k).ncard

theorem polytope : LatticePolytope4 body :=
  ⟨dimension_body,corners,Set.finite_range _,corner_integral,body_hull⟩

variable {k i j : ℕ} {full : Bool}

theorem slice_valid (hk : 2≤k) (hj : j≤k) : Section3 full body k (slice k j) :=
  ⟨⟨level j,level_rank _,rfl⟩,fun _ => slice_dimension hk hj⟩

theorem slice_compare (hk : 2≤k) (hi : i≤k) (hj : j≤k) :
    pop (slice k i) ≤ pop (slice k j) ↔ score k i ≤ score k j := by
  rw [←slice_score hk hi,←slice_score hk hj]
  exact Int.ofNat_le.symm

theorem max_iff (hk : 2≤k) (S : Set E) :
    S ∈ maximizers full body k ↔ ∃ j, Peak k j ∧ S=slice k j := by
  constructor
  · rintro ⟨⟨⟨A,hr,rfl⟩,_⟩,hi⟩
    obtain ⟨j,hj,rfl⟩ := large_horizontal hk hr (hi _ (slice_valid hk (Nat.zero_le k)))
    exact ⟨j,⟨hj,fun l hl => (slice_compare hk hl hj).mp (hi _ (slice_valid hk hl))⟩,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    refine ⟨slice_valid hk hj.1,?_⟩
    rintro _ ⟨⟨A,hr,rfl⟩,_⟩
    by_cases h : pop (slice k 0) ≤ pop (cut body k A)
    · obtain ⟨i,hi,rfl⟩ := large_horizontal hk hr h
      exact (slice_compare hk hi hj.1).mpr (hj.2 i hi)
    · exact (le_of_not_ge h).trans ((slice_compare hk (Nat.zero_le k) hj.1).mpr
        (hj.2 0 (Nat.zero_le k)))

theorem count_one (full : Bool) (k : ℕ) (hk : 2≤k) (h : ¬Tie k) : LD full body k=1 := by
  obtain ⟨j,hj⟩ := single h
  have he : maximizers full body k={slice k j} := by
    ext S
    rw [max_iff hk]
    simp [hj]
  rw [LD,he,ncard_singleton]

theorem count_two (full : Bool) (k : ℕ) (hk : 2≤k) (h : Tie k) : LD full body k=2 := by
  obtain ⟨j,hj⟩ := double h
  have he : maximizers full body k={slice k j,slice k (j+1)} := by
    ext S
    rw [max_iff hk,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨i,hi,rfl⟩
      rcases (hj i).mp hi with rfl|e
      · exact Or.inl rfl
      · exact Or.inr (by rw [e])
    · rintro (rfl|rfl)
      · exact ⟨j,(hj _).mpr (Or.inl rfl),rfl⟩
      · exact ⟨j+1,(hj _).mpr (Or.inr rfl),rfl⟩
  rw [LD,he]
  apply ncard_pair
  intro eq
  have hp := base_mem hk ((hj j).mpr (Or.inl rfl)).1
  rw [eq] at hp
  have hh : (j:ℝ)=((j+1:ℕ):ℝ) := level_mem.mp hp.2
  exact Nat.ne_of_lt (Nat.lt_succ_self j) (Nat.cast_injective (R:=ℝ) hh)

theorem formula (full : Bool) (k : ℕ) (hk : 2≤k) :
    (LD full body k=2 ↔ Tie k) ∧ (LD full body k=1 ↔ ¬Tie k) := by
  by_cases h : Tie k
  · simp [count_two full k hk h,h]
  · simp [count_one full k hk h,h]

theorem not_periodic (full : Bool) (L N : ℕ) (hl : 0<L) :
    ∃ k≥N, LD full body k ≠ LD full body (k+L) := by
  obtain ⟨k,hk,h⟩ := many (N+162*L+2)
  exact ⟨k,by omega,by rw [count_two full k (by omega) h,
    count_one full _ (by omega) (no_repeat hl (by omega) h)]; decide⟩

theorem counterexample : LatticePolytope4 body ∧
    ∀ full : Bool, ¬EventuallyQP (LD full body) :=
  ⟨polytope,fun full => no_quasi (count_one full) (count_two full)⟩

theorem conjecture_4_8_false :
    ¬∀ P : Set E, LatticePolytope4 P → EventuallyQP (LD true P) :=
  fun h => counterexample.2 true (h body counterexample.1)
end Sections
end
end

#print axioms Sections.counterexample
#print axioms Sections.conjecture_4_8_false
