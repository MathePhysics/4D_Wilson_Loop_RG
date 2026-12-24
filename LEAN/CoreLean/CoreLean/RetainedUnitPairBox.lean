module

public import CoreLean.RetainedUnitPairs
public import CoreLean.RetainedUnitLinearisingGauge

@[expose] public section

/-! # `thm:unit-lattice`(i), step 5: the gauge of a pair of blocks on the enlarged box

The per-pair inequality of the trivial lemma (`pair_bound`) contains plaquettes which leave `B¹(c)` by one layer.
The gauge of a pair is therefore taken on `B¹(c)` enlarged by one layer: the offsets from `c₋` lie in `[−h−1, h+1]`,
and in `[−h−1, 3h+2]` in the direction `κ` of `c`. As for `unit_axial_gauge`, `lem:axial-box` gives the axial
transports from `c₋` (`axialUE`), with `V^u = e^{iA}` on the bonds of the enlarged box, `A ∈ 𝔤`, and
`‖A(b)‖ ≤ (π/2)√N(6h+5)α` if the plaquettes with corners in the enlarged box are at most `α`. -/

open Matrix NormedSpace Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo AxialReference RelativeAverage
  StraightExtension AxialBox

variable {N : ℕ} {n : ℕ} [NeZero n]

/-- The lower offsets of the enlarged box. -/
def loE (h : ℕ) : Fin 4 → ℤ := fun _ => -((h : ℤ) + 1)

/-- The upper offsets of the enlarged box of a bond in the direction `κ`. -/
def hiE (h : ℕ) (κ : Fin 4) : Fin 4 → ℤ := fun σ => if σ = κ then 3 * h + 2 else (h : ℤ) + 1

/-- The enlarged box of the bond `(y, κ)`. -/
def InE (y : Site n) (h : ℕ) (κ : Fin 4) (z : Site n) : Prop := LatticePaths.InBox (loE h) (hiE h κ) (rep y (h + 1) z)

/-- The axial transports from `y` on the enlarged box. -/
def axialUE (V : Config N n) (y : Site n) (h : ℕ) : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  fun z => V.hol (stair y (rep y (h + 1) z) [0, 1, 2, 3] 0)

lemma rep_add_unit_E (hn : 4 * h + 8 ≤ n) {y z : Site n} {κ ν : Fin 4} (hz : InE y h κ z) :
    rep y (h + 1) (z + unit n ν) = rep y (h + 1) z + Pi.single ν 1 := by
  funext σ
  by_cases hσ : σ = ν
  · subst hσ
    simp only [Pi.add_apply, Pi.single_eq_same]
    have hb := hz σ
    simp only [loE, hiE] at hb
    have hb2 : rep y (h + 1) z σ ≤ 3 * h + 2 := by split_ifs at hb <;> linarith [hb.2]
    have hn' : (4 * h + 8 : ℤ) ≤ n := by exact_mod_cast hn
    refine (rep_unique y (h + 1) (a := rep y (h + 1) z σ + 1) (by push_cast; linarith [hb.1])
      (by push_cast; linarith) ?_).symm
    push_cast
    rw [rep_cast]
    simp only [unit, Pi.add_apply, Pi.single_eq_same]
    ring
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero]
    exact rep_add_unit_ne y (h + 1) hσ

lemma sum_natAbs_E_le {κ : Fin 4} {v : Fin 4 → ℤ} (hv : LatticePaths.InBox (loE h) (hiE h κ) v) :
    ((Finset.univ.sum fun σ => (v σ).natAbs : ℕ) : ℝ) ≤ 6 * h + 5 := by
  have hb : ∀ σ, (v σ).natAbs ≤ if σ = κ then 3 * h + 2 else h + 1 := fun σ => by
    have := hv σ
    simp only [loE, hiE] at this
    have hz : ((v σ).natAbs : ℤ) ≤ (if σ = κ then 3 * h + 2 else h + 1 : ℕ) := by
      rw [Int.natCast_natAbs, abs_le]
      split_ifs at this ⊢ with hσ <;> push_cast <;> constructor <;> linarith [this.1, this.2]
    exact_mod_cast hz
  have hs : (Finset.univ.sum fun σ => (v σ).natAbs) ≤ 6 * h + 5 := by
    refine (Finset.sum_le_sum fun σ _ => hb σ).trans ?_
    fin_cases κ <;> simp [Fin.sum_univ_four] <;> omega
  exact_mod_cast hs

/-- **The gauge of a pair on the enlarged box** (`lem:axial-box` at `y₀ = c₋`, `m = 6h + 5`). -/
theorem enlarged_axial_gauge (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ rA : ℝ, 0 < rA ∧ ∀ {n : ℕ} [NeZero n] {h : ℕ} (V : Config N n), IsGField G V → ∀ (y : Site n) (κ : Fin 4)
      (α : ℝ), 4 * h + 8 ≤ n → 0 ≤ α →
      (∀ μ' ν x, PlaqIn (boxR y (loE h) (hiE h κ)) μ' ν x →
        hs (((plaq V μ' ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α) →
      Real.sqrt N * (6 * h + 5) * α ≤ rA →
      ∃ A : Form1 N n,
        (∀ ν z, InE y h κ z → InE y h κ (z + unit n ν) →
          A ν z ∈ G.lie ∧ ‖A ν z‖ ≤ Real.pi / 2 * (Real.sqrt N * (6 * h + 5) * α) ∧
          (V.gauge (axialUE V y h)) ν z = expU (Complex.I • A ν z)) ∧
        (∀ z, axialUE V y h z ∈ G.carrier) ∧ axialUE V y h y = 1 := by
  obtain ⟨rA, hrA, hax⟩ := axial_box G hGc
  refine ⟨rA, hrA, fun {n} _ {h} V hV y κ α hn hα hP hr => ?_⟩
  have h0 : LatticePaths.InBox (loE h) (hiE h κ) 0 := fun σ => by
    simp only [loE, hiE, Pi.zero_apply]; split_ifs <;> constructor <;> omega
  have hm : ∀ v, LatticePaths.InBox (loE h) (hiE h κ) v →
      ((Finset.univ.sum fun σ => (v σ).natAbs : ℕ) : ℝ) ≤ 6 * h + 5 := fun v hv => sum_natAbs_E_le hv
  obtain ⟨-, h2, h3, -⟩ := hax V hV y (loE h) (hiE h κ) h0 (6 * h + 5) α hm hα hP hr
  choose! Af hAf using h3
  refine ⟨fun ν z => Af (rep y (h + 1) z) ν, fun ν z hz hz' => ?_, fun z => hV.hol_mem _, ?_⟩
  · have he := rep_add_unit_E (ν := ν) hn hz
    have hv' : LatticePaths.InBox (loE h) (hiE h κ) (rep y (h + 1) z + Pi.single ν 1) := he ▸ hz'
    obtain ⟨hA1, hA2, hA3⟩ := hAf (rep y (h + 1) z) ν hz hv'
    refine ⟨hA1, hA3, ?_⟩
    rw [← hA2]
    simp only [Config.gauge, axialUE, he]
    congr 2
    simp only [Config.val, if_true, ofs_rep]
  · have hr0 : rep y (h + 1) y = 0 := by
      have := rep_ofs (n := n) y (h + 1) (v := 0) fun σ => by
        simp only [Pi.zero_apply]; constructor <;> omega
      rwa [show ofs y (0 : Fin 4 → ℤ) = y by funext σ; simp [ofs]] at this
    simp only [axialUE, hr0]
    exact h2

/-! ### Locality in `B` -/

open Classical in
/-- The restriction of a form to the bonds with both ends in a set of sites. -/
def restP (P : Site n → Prop) : Form1 N n →L[ℂ] Form1 N n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B ρ w => if P w ∧ P (w + unit n ρ) then B ρ w else 0
      map_add' := fun B B' => by funext ρ w; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c B => by funext ρ w; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }

lemma restP_apply_of (P : Site n → Prop) (B : Form1 N n) {ρ : Fin 4} {w : Site n} (hw : P w)
    (hw' : P (w + unit n ρ)) : restP P B ρ w = B ρ w := by
  classical
  show (if P w ∧ P (w + unit n ρ) then B ρ w else 0) = B ρ w
  rw [if_pos ⟨hw, hw'⟩]

lemma norm_restP_le (P : Site n → Prop) (B : Form1 N n) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ ρ w, P w → P (w + unit n ρ) → ‖B ρ w‖ ≤ M) : ‖restP P B‖ ≤ M := by
  classical
  refine (pi_norm_le_iff_of_nonneg hM).2 fun ρ => (pi_norm_le_iff_of_nonneg hM).2 fun w => ?_
  show ‖(if P w ∧ P (w + unit n ρ) then B ρ w else 0)‖ ≤ M
  split_ifs with h
  · exact hB ρ w h.1 h.2
  · rw [norm_zero]; exact hM

/-- `e^{iB}e^{iA'}` on a path depends only on the values of `B` on the bonds of the path. -/
lemma W2_hol_local (A' : Form1 N n) (P : Site n → Prop) (γ : List (Bond n))
    (hγ : ∀ t ∈ γ, P t.site ∧ P t.plus) (B : Form1 N n) :
    (W2 A' (restP P B)).hol γ = (W2 A' B).hol γ := by
  refine hol_congr_of _ fun t ht => ?_
  obtain ⟨h1, h2⟩ := hγ t ht
  refine val_eq_of_pos (S := P) (fun ρ w hw hw' => ?_) t h1 h2
  simp only [W2, moveC, restP_apply_of P B hw hw']

lemma hFun_local (γ : List (Bond n)) (P : Site n → Prop) (hγ : ∀ t ∈ γ, P t.site ∧ P t.plus)
    (A' B : Form1 N n) : hFun γ A' (restP P B) = hFun γ A' B := by
  unfold hFun
  rw [W2_hol_local A' P γ hγ B]

/-- The linear part of a function which depends only on the restriction of `B` reads only the restriction. -/
lemma fderiv_comp_restP {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] (f : Form1 N n → Z)
    (P : Site n → Prop) (hf : ∀ B, f (restP P B) = f B) (hd : DifferentiableAt ℂ f 0) (B : Form1 N n) :
    fderiv ℂ f 0 B = fderiv ℂ f 0 (restP P B) := by
  have e : f = f ∘ restP P := funext fun B => (hf B).symm
  have hd' : DifferentiableAt ℂ f (restP P 0) := by rw [map_zero]; exact hd
  have hc := hd'.hasFDerivAt.comp (0 : Form1 N n) (restP P).hasFDerivAt
  rw [map_zero] at hc
  conv_lhs => rw [e, hc.fderiv]
  rfl

lemma BsumL_local (γ : List (Bond n)) (P : Site n → Prop) (hγ : ∀ t ∈ γ, P t.site ∧ P t.plus)
    (B : Form1 N n) : BsumL γ (restP P B) = BsumL γ B := by
  induction γ with
  | nil => simp [BsumL]
  | cons t γ ih =>
    rw [BsumL_cons, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
      ih fun t' ht' => hγ t' (List.mem_cons_of_mem _ ht')]
    congr 1
    obtain ⟨h1, h2⟩ := hγ t List.mem_cons_self
    obtain ⟨z, ρ, s⟩ := t
    cases s
    · simp only [Bond.plus, Bool.false_eq_true, ↓reduceIte] at h1 h2
      have h2' : P (z - unit n ρ + unit n ρ) := by rwa [sub_add_cancel]
      simp [bondL, restP_apply_of P B h2 h2']
    · simp only [Bond.plus, ↓reduceIte] at h1 h2
      simp [bondL, restP_apply_of P B h1 h2]

lemma tFun_local {h : ℕ} (hn : 4 * h + 2 ≤ n) (y : Site n) (x : Pts h) (A' B : Form1 N n) :
    tFun y h x A' (restP (Bm y h) B) = tFun y h x A' B := by
  unfold tFun
  rw [trans_local hn (V := W2 A' (restP (Bm y h) B)) (V' := W2 A' B) (fun ρ w hw hw' => by
    simp only [W2, moveC, restP_apply_of (Bm y h) B hw hw']) x]

lemma Gfun_local {h : ℕ} (hn : 4 * h + 2 ≤ n) (y : Site n) (μ : Fin 4) (A' B : Form1 N n) :
    Gfun y μ h A' (restP (InBc y h μ) B) = Gfun y μ h A' B := by
  unfold Gfun unitLog
  rw [avgM_local hn (V := moveC (moveC (oneC (N := N)) A') (restP (InBc y h μ) B))
    (V' := moveC (moveC (oneC (N := N)) A') B) (fun ρ w hw hw' => by
      simp only [moveC, restP_apply_of (InBc y h μ) B hw hw'])]

/-! ### The enlarged box contains the blocks, `B¹(c)`, and the corners of the plaquettes based in the blocks -/

lemma inE_ofs {h : ℕ} (hn : 4 * h + 8 ≤ n) (y : Site n) (κ : Fin 4) {v : Fin 4 → ℤ}
    (hv : LatticePaths.InBox (loE h) (hiE h κ) v) : InE y h κ (ofs y v) := by
  have hn' : (4 * h + 8 : ℤ) ≤ n := by exact_mod_cast hn
  have hr : rep y (h + 1) (ofs y v) = v := rep_ofs y (h + 1) fun σ => by
    have := hv σ
    simp only [loE, hiE] at this
    constructor
    · push_cast; linarith [this.1]
    · push_cast; split_ifs at this <;> linarith [this.2]
  unfold InE
  rw [hr]
  exact hv

lemma inE_of_inBc {h : ℕ} (hn : 4 * h + 8 ≤ n) {y z : Site n} {κ : Fin 4} (hz : InBc y h κ z) : InE y h κ z := by
  have hb := inBox_rep (μ := κ) hz
  rw [← ofs_rep y h z]
  refine inE_ofs hn y κ fun σ => ?_
  have := hb σ
  simp only [loB, hiB, loE, hiE] at this ⊢
  split_ifs at this ⊢ <;> constructor <;> linarith [this.1, this.2]

lemma inE_of_bm {h : ℕ} (hn : 4 * h + 8 ≤ n) {y z : Site n} (κ : Fin 4) (hz : Bm y h z) : InE y h κ z :=
  inE_of_inBc hn (Or.inl hz)

/-- The corner `z + Σ s_ρe_ρ` of a plaquette based at a point of the block of `y` or of `y + Le_κ`. -/
lemma inE_corner {h : ℕ} (hn : 4 * h + 8 ≤ n) (y : Site n) (κ : Fin 4) (x : Pts h) (t : ℕ) (ht : t ≤ 1)
    (μ ν : Fin 4) (s₁ s₂ : ℕ) (hs₁ : s₁ ≤ 1) (hs₂ : s₂ ≤ 1) (hμν : μ ≠ ν) :
    InE y h κ (ofs y (offP h x + Pi.single κ ((t * (2 * h + 1) : ℕ) : ℤ)) + s₁ • unit n μ + s₂ • unit n ν) := by
  have e : ofs y (offP h x + Pi.single κ ((t * (2 * h + 1) : ℕ) : ℤ)) + s₁ • unit n μ + s₂ • unit n ν =
      ofs y (offP h x + Pi.single κ ((t * (2 * h + 1) : ℕ) : ℤ) + Pi.single μ (s₁ : ℤ) + Pi.single ν (s₂ : ℤ)) := by
    simp only [ofs_add_single, natCast_zsmul]
  rw [e]
  refine inE_ofs hn y κ fun σ => ?_
  have hx := offP_inM h x σ
  have hσμν : ¬(σ = μ ∧ σ = ν) := fun h' => hμν (h'.1.symm.trans h'.2)
  simp only [loE, hiE, Pi.add_apply]
  by_cases h1 : σ = κ <;> by_cases h2 : σ = μ <;> by_cases h3 : σ = ν <;>
    simp_all [Pi.single_apply] <;> push_cast <;> constructor <;> nlinarith [hx.1, hx.2]

/-! ### The three comparisons at a pair -/

lemma Ad_Ad_inv' (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (X : Matrix (Fin N) (Fin N) ℂ) : Ad W (Ad W⁻¹ X) = X := by
  simpa using Ad_inv_Ad W⁻¹ X

lemma circ_eq_BsumL (B : Form1 N n) (μ ν : Fin 4) (z : Site n) : circ B μ ν z = BsumL (plaqPath μ ν z) B := by
  simp only [circ, BsumL, plaqPath, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    ContinuousLinearMap.add_apply, bondL, ↓reduceIte, Bool.false_eq_true, ContinuousLinearMap.neg_apply, evalL,
    ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.proj_apply]
  rw [show z + unit n μ + unit n ν - unit n μ = z + unit n ν by abel, add_sub_cancel_right]
  abel

/-- **(C1) The circulation**: `‖∂(Ad_uB)(p) − Ad_{u(z)}∂_VB(p)‖ ≤ 8·128²‖A‖‖1_E Ad_uB‖`. -/
theorem circ_compare (V : Config N n) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N n)
    {P : Site n → Prop} (hgauge : ∀ ρ w, P w → P (w + unit n ρ) → V.gauge u ρ w = moveC (oneC (N := N)) A ρ w)
    (hA : ‖A‖ ≤ 1 / 512) (μ ν : Fin 4) (z : Site n) (hz : P z) (h1 : P (z + unit n μ)) (h2 : P (z + unit n ν))
    (h3 : P (z + unit n μ + unit n ν)) (B : Form1 N n) :
    ‖circ (AdF u B) μ ν z - Ad (u z) (circV V μ ν z B)‖ ≤ 8 * 128 ^ 2 * ‖A‖ * ‖restP P (AdF u B)‖ := by
  have hγ := plaqPath_ends (P := P) hz h1 h2 h3
  have hc := circV_gauge V u μ ν z A hz h1 h2 h3 hgauge (hA.trans (by norm_num)) B
  rw [hc, Ad_Ad_inv', circ_eq_BsumL]
  set X := AdF u B
  have hd : DifferentiableAt ℂ (fun B' => hFun (plaqPath μ ν z) A B') 0 := by
    have hs : ((plaqPath μ ν z).length : ℝ) * (‖((A, (0 : Form1 N n)) : Form1 N n × Form1 N n).1‖ +
        ‖((A, (0 : Form1 N n)) : Form1 N n × Form1 N n).2‖) ≤ 1 / 16 := by
      simp only [plaqPath, List.length_cons, List.length_nil, norm_zero, add_zero]; push_cast; linarith
    exact ((hFun_analyticAt (plaqPath μ ν z) (A, 0) hs).comp (f := fun B' : Form1 N n => (A, B'))
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  rw [← BsumL_local _ P hγ X, fderiv_comp_restP _ P (fun B' => hFun_local _ P hγ A B') hd X]
  have hl := hFun_lipschitz (plaqPath μ ν z) (by simp [plaqPath]) A
    (by simp only [plaqPath, List.length_cons, List.length_nil]; push_cast; linarith) (restP P X)
  rw [norm_sub_rev]
  refine hl.trans (le_of_eq ?_)
  simp only [plaqPath, List.length_cons, List.length_nil]
  push_cast
  ring

/-- **(C2) The transports**: `‖B̄(Ad_uB)(w, x) − Ad_{u(w)}B̃_V(w, x)B‖ ≤ 8(2¹⁵h)²‖A‖‖1_{B(w)}Ad_uB‖`. -/
theorem Btil_compare {h : ℕ} (hh : 1 ≤ h) (hn : 4 * h + 2 ≤ n) (V : Config N n)
    (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ z, ((u z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ)
    (w : Site n) (x : Pts h) (A : Form1 N n)
    (hgauge : ∀ μ z, Bm w h z → Bm w h (z + unit n μ) → V.gauge u μ z = moveC (oneC (N := N)) A μ z)
    (hA : ‖A‖ ≤ 1 / (2 ^ 17 * h)) (B : Form1 N n) :
    ‖Btil (oneC (N := N)) w h x (AdF u B) - Ad (u w) (Btil V w h x B)‖ ≤
      8 * (2 ^ 15 * h) ^ 2 * ‖A‖ * ‖restP (Bm w h) (AdF u B)‖ := by
  have hl : (0 : ℝ) < h := by exact_mod_cast hh
  have hA' : 4 * (h : ℝ) * ‖A‖ < 1 / 8192 := by
    have : 4 * (h : ℝ) * ‖A‖ ≤ 4 * h * (1 / (2 ^ 17 * h)) := mul_le_mul_of_nonneg_left hA (by positivity)
    have e : 4 * (h : ℝ) * (1 / (2 ^ 17 * h)) = 1 / 32768 := by field_simp; norm_num
    linarith
  rw [Btil_gauge hn V u hu w x A hgauge hA' B, Ad_Ad_inv']
  set X := AdF u B
  have hdA : DifferentiableAt ℂ (fun B' => tFun w h x A B') 0 := by
    have hs : 4 * (h : ℝ) * (‖((A, (0 : Form1 N n)) : Form1 N n × Form1 N n).1‖ +
        ‖((A, (0 : Form1 N n)) : Form1 N n × Form1 N n).2‖) ≤ 1 / 4096 := by simp; linarith
    exact ((tFun_analyticAt w h x (A, 0) hs).comp (f := fun B' : Form1 N n => (A, B'))
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hd0 : DifferentiableAt ℂ (fun B' => tFun w h x (0 : Form1 N n) B') 0 := by
    have hs : 4 * (h : ℝ) * (‖(((0 : Form1 N n), (0 : Form1 N n)) : Form1 N n × Form1 N n).1‖ +
        ‖(((0 : Form1 N n), (0 : Form1 N n)) : Form1 N n × Form1 N n).2‖) ≤ 1 / 4096 := by simp
    exact ((tFun_analyticAt w h x (0, 0) hs).comp (f := fun B' : Form1 N n => ((0 : Form1 N n), B'))
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  rw [← tFun_linear_one w h x,
    fderiv_comp_restP _ (Bm w h) (fun B' => tFun_local hn w x 0 B') hd0 X,
    fderiv_comp_restP _ (Bm w h) (fun B' => tFun_local hn w x A B') hdA X, tFun_linear_one w h x]
  rw [norm_sub_rev]
  exact tFun_lipschitz w h hh x A hA (restP (Bm w h) X)

/-- **(C3) `L·Q̃`**: `‖L·Q̃(id)(Ad_uB) − Ad_{u(y)}L·Q̃_VB‖ ≤ 8(256L)²‖A‖‖1_{B¹(c)}Ad_uB‖`. -/
theorem LQt_compare {h : ℕ} (hn : 4 * h + 2 ≤ n) (V : Config N n) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (y : Site n) (κ : Fin 4) (A : Form1 N n)
    (hgauge : ∀ ν z, BondBc y h κ ν z → V.gauge u ν z = moveC (oneC (N := N)) A ν z)
    (hA : ‖A‖ ≤ 1 / (1024 * Lr h)) (B : Form1 N n) :
    ‖((2 * h + 1 : ℕ) : ℂ) • Qt (oneC (N := N)) y κ h (AdF u B) -
        Ad (u y) (((2 * h + 1 : ℕ) : ℂ) • Qt V y κ h B)‖ ≤
      8 * (256 * Lr h) ^ 2 * ‖A‖ * ‖restP (InBc y h κ) (AdF u B)‖ := by
  have hL := Lr_pos h
  have hA' : ‖A‖ ≤ 1 / (512 * Lr h) := hA.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  rw [LQt_gauge hn V u y κ A hgauge hA' B, Ad_Ad_inv']
  set X := AdF u B
  have hsm (A₀ : Form1 N n) (hA₀ : ‖A₀‖ ≤ 1 / (1024 * Lr h)) :
      DifferentiableAt ℂ (fun B' => Gfun y κ h A₀ B') 0 := by
    have hs : ((2 * h + 1 : ℕ) : ℝ) * (‖((A₀, (0 : Form1 N n)) : Form1 N n × Form1 N n).1‖ +
        ‖((A₀, (0 : Form1 N n)) : Form1 N n × Form1 N n).2‖) ≤ 1 / 128 := by
      simp only [norm_zero, add_zero]
      calc Lr h * ‖A₀‖ ≤ Lr h * (1 / (1024 * Lr h)) := mul_le_mul_of_nonneg_left hA₀ hL.le
        _ ≤ 1 / 128 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact ((Gfun_analyticAt y κ (A₀, 0) hs).comp (f := fun B' : Form1 N n => (A₀, B'))
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  have eQ (A₀ : Form1 N n) (Y : Form1 N n) : ((2 * h + 1 : ℕ) : ℂ) • Qt (moveC (oneC (N := N)) A₀) y κ h Y =
      fderiv ℂ (fun B' => Gfun y κ h A₀ B') 0 Y := by
    rw [← ContinuousLinearMap.smul_apply, LQt_eq']; rfl
  have e1 : ((2 * h + 1 : ℕ) : ℂ) • Qt (oneC (N := N)) y κ h X =
      ((2 * h + 1 : ℕ) : ℂ) • Qt (moveC (oneC (N := N)) 0) y κ h X := by rw [moveC_zero]
  rw [e1, eQ, eQ, fderiv_comp_restP _ (InBc y h κ) (fun B' => Gfun_local hn y κ 0 B') (hsm 0 (by simp; positivity)) X,
    fderiv_comp_restP _ (InBc y h κ) (fun B' => Gfun_local hn y κ A B') (hsm A hA) X, ← eQ, ← eQ, moveC_zero]
  rw [norm_sub_rev]
  exact LQt_lipschitz y κ h A hA (restP (InBc y h κ) X)

end RetainedUnit
end CoreLean
