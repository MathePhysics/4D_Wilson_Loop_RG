import CoreLean.UnitLatticeIVIso

/-! # The proof of `thm:unit-lattice`(iv)(b): the Landau side under the isometries

BALABAN_CORE.tex, l. 7929: "the operators of Definitions `def:operators` and `def:landau-operators`, being defined by
the sequence and the pair, are transported". This module builds the transports, from the bottom:
* L1, the linear part `Q(V)` of the relative average: `Q = Q^{pl} + L⁻¹(Ad_MΛ(c₊) − Λ(c₋))` (`two_linear_parts`), with
  `Q^{pl} = Q̃` transported (`Qt_config`, `Qt_config_neg`) and the site factors transported near `0` (`trans_config`,
  the points of the blocks permuted by `ptsEquiv`), so that `Λ` is transported; at a reflected bond the two ends are
  exchanged and `M(rV)(c') = M(V)(c)⁻¹`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField
namespace SignedPerm

open AverageHolo LatticePaths BlockPaths RelativeAverage

variable {N : ℕ} {n : ℕ} (P : SignedPerm)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### L1: the site factors, `Λ`, and `Q` at one bond -/

/-- **The site factors are transported** near `B = 0`: `v_{rV}(B')(ry) = v_V(B)(y)` when the transports from `y` at `V`
and from `ry` at `rV` are good (`eventually_goodAt`, `moveC_config`, `trans_config`, the points of the block permuted). -/
lemma siteFactor_config [NeZero n] (t y : Site n) (V : Config N n) (h : ℕ) (hg : GoodAt V y h)
    (hg' : GoodAt (P.config t V) (P.apply y + t) h) :
    ∀ᶠ B in nhds (0 : Form1 N n),
      siteFactor (P.config t V) (RetainedUnit.isoForm P t V B) (P.apply y + t) h = siteFactor V B y h := by
  have hT0 : Filter.Tendsto (P.isoFormL t V) (nhds 0) (nhds 0) := by
    have := (P.isoFormL t V).continuous.tendsto 0
    rwa [map_zero] at this
  filter_upwards [eventually_goodAt hg, hT0.eventually (eventually_goodAt hg')] with B h1 h2
  rw [isoFormL_apply, ← moveC_config] at h2
  unfold siteFactor
  rw [← moveC_config]
  have e : (∑ x : Pts h, LogM ((trans (P.config t (moveC V B)) (P.apply y + t) h x *
      (trans (P.config t V) (P.apply y + t) h x)⁻¹ : GLN) : Mat)) =
      ∑ x : Pts h, LogM ((trans (moveC V B) y h x * (trans V y h x)⁻¹ : GLN) : Mat) := by
    refine (Fintype.sum_equiv (P.ptsEquiv h) _ _ fun x => ?_).symm
    simp only [ptsEquiv, Equiv.coe_fn_mk]
    rw [P.trans_config t y (moveC V B) h x h1 h2, P.trans_config t y V h x hg hg']
  rw [e]

/-- **`Λ` is transported**: `Λ_{rV}(ry)B' = Λ_V(y)B` (`siteFactor_config`, the derivative through `isoFormCLE`). -/
lemma Lam_config [NeZero n] (t y : Site n) (V : Config N n) (h : ℕ) (hg : GoodAt V y h)
    (hg' : GoodAt (P.config t V) (P.apply y + t) h) (B : Form1 N n) :
    Lam (P.config t V) (P.apply y + t) h (RetainedUnit.isoForm P t V B) = Lam V y h B := by
  have hev : (fun B' => (1 / Complex.I : ℂ) • LogM ((siteFactor (P.config t V) B' (P.apply y + t) h : GLN) : Mat)) ∘
      P.isoFormCLE t V =ᶠ[nhds 0] fun B => (1 / Complex.I : ℂ) • LogM ((siteFactor V B y h : GLN) : Mat) := by
    filter_upwards [P.siteFactor_config t y V h hg hg'] with B hB
    simp only [Function.comp_apply, isoFormCLE_apply, hB]
  have h1 := (P.isoFormCLE t V).comp_right_fderiv (𝕜 := ℂ)
    (f := fun B' => (1 / Complex.I : ℂ) • LogM ((siteFactor (P.config t V) B' (P.apply y + t) h : GLN) : Mat))
    (x := 0)
  rw [map_zero] at h1
  have e := congrArg (fun F : Form1 N n →L[ℂ] Mat => F B) (h1.symm.trans hev.fderiv_eq)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, isoFormCLE_apply] at e
  exact e

/-- The upper end of the image of a bond in a direction which is not reflected. -/
lemma cPlus_iso [NeZero n] (t y : Site n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = false) :
    cPlus (P.apply y + t) (P.σ μ) h = P.apply (cPlus y μ h) + t := by
  unfold cPlus
  rw [P.apply_ofs, P.intP_single, ofs_add_right]
  simp only [hf, Bool.false_eq_true, ↓reduceIte]

/-- At a reflected bond, the image of the upper end is the first end `cNeg` of the positive representative. -/
lemma iso_cPlus_neg [NeZero n] (t y : Site n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = true) :
    P.apply (cPlus y μ h) + t = P.cNeg t y μ h := by
  unfold cPlus cNeg
  rw [P.apply_ofs, P.intP_single, ofs_add_right]
  simp only [hf, ↓reduceIte]

/-- At a reflected bond, the upper end of the positive representative is the image of the first end. -/
lemma cPlus_cNeg [NeZero n] (t y : Site n) (μ : Fin 4) (h : ℕ) :
    cPlus (P.cNeg t y μ h) (P.σ μ) h = P.apply y + t := by
  unfold cPlus cNeg
  rw [ofs_ofs, ← Pi.single_add, neg_add_cancel, Pi.single_zero, ofs_zero]

/-- `Q = Q^{pl} + L⁻¹(Ad_MΛ(c₊) − Λ(c₋))` (`two_linear_parts`). -/
lemma Qlin_eq_parts [NeZero n] {V : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ} (hg : GoodAt V y h)
    (hg' : GoodAt V (cPlus y μ h) h) (hl : LoopsGood V y μ h) (B : Form1 N n) :
    Qlin V y μ h B = RetainedUnit.Qt V y μ h B +
      (((2 * h + 1 : ℕ) : ℂ))⁻¹ • (Ad (avgM V y μ h) (Lam V (cPlus y μ h) h B) - Lam V y h B) := by
  have e := congrArg (fun F : (Fin 4 → Site n → Mat) →L[ℂ] Mat => F B) (two_linear_parts hg hg' hl)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    AdL_apply] at e
  rw [show RetainedUnit.Qt V y μ h B = Qpl V y μ h B from rfl, e]
  abel

/-- **The conditions at a bond under an isometry**: the transports from both ends and the loops are good at `V`, the
transports from the images of the ends are good at `rV`, and the loops of the image (of its positive representative,
within `¼`, when the direction is reflected) are good at `rV`. -/
structure BondIso [NeZero n] (t : Site n) (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) : Prop where
  good0 : GoodAt V y h
  good1 : GoodAt V (cPlus y μ h) h
  loops : LoopsGood V y μ h
  good0' : GoodAt (P.config t V) (P.apply y + t) h
  good1' : GoodAt (P.config t V) (P.apply (cPlus y μ h) + t) h
  loops_pos : P.neg μ = false → LoopsGood (P.config t V) (P.apply y + t) (P.σ μ) h
  loops_neg : P.neg μ = true → ∀ x Γ Γ', ‖(((P.config t V).hol (lpath (P.cNeg t y μ h) (P.σ μ) (2 * h + 1) (offP h)
    (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ < 1 / 4

/-- **`Q` at a bond in a direction which is not reflected is transported**: `Q(rV)(rc)B' = Q(V)(c)B`. -/
theorem Qlin_config [NeZero n] (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = false)
    (hb : P.BondIso t V y μ h) (B : Form1 N n) :
    Qlin (P.config t V) (P.apply y + t) (P.σ μ) h (RetainedUnit.isoForm P t V B) = Qlin V y μ h B := by
  have hc := P.cPlus_iso t y μ h hf
  rw [Qlin_eq_parts hb.good0' (by rw [hc]; exact hb.good1') (hb.loops_pos hf), Qlin_eq_parts hb.good0 hb.good1 hb.loops,
    P.Qt_config t y V μ h hf, P.avgM_config t y V μ h hf, hc, P.Lam_config t _ V h hb.good1 hb.good1',
    P.Lam_config t y V h hb.good0 hb.good0']

/-- The loops of the positive representative of a reflected bond are good at `rV` (within `¼`). -/
lemma loopsGood_cNeg [NeZero n] {t y : Site n} {V : Config N n} {μ : Fin 4} {h : ℕ} (hf : P.neg μ = true)
    (hb : P.BondIso t V y μ h) : LoopsGood (P.config t V) (P.cNeg t y μ h) (P.σ μ) h :=
  fun x Γ Γ' => (hb.loops_neg hf x Γ Γ').trans (by norm_num)

/-- **`Q` at a bond in a reflected direction**: `Q(rV)(c')B' = -Ad_{M(V)(c)⁻¹}Q(V)(c)B` for the positive representative
`c'` of `rc` (the two ends exchanged, `M(rV)(c') = M(V)(c)⁻¹`). -/
theorem Qlin_config_neg [NeZero n] (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = true)
    (hb : P.BondIso t V y μ h) (B : Form1 N n) :
    Qlin (P.config t V) (P.cNeg t y μ h) (P.σ μ) h (RetainedUnit.isoForm P t V B) =
      -Ad (avgM V y μ h)⁻¹ (Qlin V y μ h B) := by
  have hc := P.cPlus_cNeg t y μ h
  have hn := P.iso_cPlus_neg t y μ h hf
  have hg0 : GoodAt (P.config t V) (P.cNeg t y μ h) h := by rw [← hn]; exact hb.good1'
  rw [Qlin_eq_parts hg0 (by rw [hc]; exact hb.good0') (P.loopsGood_cNeg hf hb),
    Qlin_eq_parts hb.good0 hb.good1 hb.loops, P.Qt_config_neg t y V μ h hf (hb.loops_neg hf),
    P.avgM_config_neg t y V μ h hf fun x Γ Γ' => (hb.loops_neg hf x Γ Γ').le, hc,
    P.Lam_config t y V h hb.good0 hb.good0', ← hn, P.Lam_config t _ V h hb.good1 hb.good1']
  simp only [Ad_add, Ad_smul, Ad_sub, Ad_neg, Ad_inv_Ad, smul_sub, smul_neg]
  abel

/-! ### The boxes of the bonds under the isometries -/

/-- The inverse of `intP`. -/
def intPinv (w : Fin 4 → ℤ) : Fin 4 → ℤ := fun μ => if P.neg μ then -w (P.σ μ) else w (P.σ μ)

lemma intP_intPinv (w : Fin 4 → ℤ) : P.intP (P.intPinv w) = w := by
  funext ν
  simp only [intP, intPinv, Equiv.apply_symm_apply]
  split_ifs <;> simp

/-- A point of `B(c̃₋) ∪ B(c̃₊)` is `y + v` for an offset `v` of one of the two blocks. -/
lemma inBoxB_iff_ofs [NeZero n] {h : ℕ} (hn : 4 * h + 2 ≤ n) (y : Site n) (μ : Fin 4) (x : Site n) :
    RelativeAverage.InBoxB y h μ x ↔
      ∃ v, (AxialReference.InM h v ∨ AxialReference.InP h μ v) ∧ ofs y v = x := by
  constructor
  · intro hx
    exact ⟨AxialReference.rep y h x, hx, RetainedUnit.ofs_rep y h x⟩
  · rintro ⟨v, hv, rfl⟩
    have hr : ∀ σ, -(h : ℤ) ≤ v σ ∧ v σ ≤ n - 1 - h := fun σ => by
      have hn' : (4 * h + 2 : ℤ) ≤ n := by exact_mod_cast hn
      rcases hv with hv | hv
      · exact ⟨(hv σ).1, by linarith [(hv σ).2]⟩
      · by_cases hσ : σ = μ
        · exact ⟨by linarith [((hv σ).2 hσ).1], by linarith [((hv σ).2 hσ).2]⟩
        · exact ⟨((hv σ).1 hσ).1, by linarith [((hv σ).1 hσ).2]⟩
    show AxialReference.Bm y h (ofs y v) ∨ AxialReference.Bp y h μ (ofs y v)
    unfold AxialReference.Bm AxialReference.Bp
    rw [AxialReference.rep_ofs y h hr]
    exact hv

lemma inM_intP {h : ℕ} (v : Fin 4 → ℤ) : AxialReference.InM h (P.intP v) ↔ AxialReference.InM h v := by
  constructor
  · intro hv σ
    have := hv (P.σ σ)
    rw [intP_apply_σ] at this
    split_ifs at this <;> constructor <;> linarith [this.1, this.2]
  · intro hv ν
    simp only [intP]
    split_ifs <;> constructor <;> linarith [(hv (P.σ.symm ν)).1, (hv (P.σ.symm ν)).2]

lemma inP_intP_pos {h : ℕ} {μ : Fin 4} (hf : P.neg μ = false) (v : Fin 4 → ℤ) :
    AxialReference.InP h (P.σ μ) (P.intP v) ↔ AxialReference.InP h μ v := by
  constructor
  · intro hv σ
    have := hv (P.σ σ)
    rw [intP_apply_σ] at this
    refine ⟨fun hσ => ?_, fun hσ => ?_⟩
    · have h1 := this.1 (fun e => hσ (P.σ.injective e))
      split_ifs at h1 <;> constructor <;> linarith [h1.1, h1.2]
    · subst hσ
      have h2 := this.2 rfl
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h2
      exact h2
  · intro hv ν
    obtain ⟨σ, rfl⟩ : ∃ σ, ν = P.σ σ := ⟨P.σ.symm ν, (Equiv.apply_symm_apply _ _).symm⟩
    rw [intP_apply_σ]
    refine ⟨fun hσ => ?_, fun hσ => ?_⟩
    · have h1 := (hv σ).1 (fun e => hσ (by rw [e]))
      split_ifs <;> constructor <;> linarith [h1.1, h1.2]
    · have hσ' : σ = μ := P.σ.injective hσ
      subst hσ'
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact (hv σ).2 rfl

lemma inM_intP_neg {h : ℕ} {μ : Fin 4} (hf : P.neg μ = true) (v : Fin 4 → ℤ) :
    AxialReference.InM h (P.intP v + Pi.single (P.σ μ) ((2 * h + 1 : ℕ) : ℤ)) ↔ AxialReference.InP h μ v := by
  constructor
  · intro hv σ
    have := hv (P.σ σ)
    rw [Pi.add_apply, intP_apply_σ] at this
    refine ⟨fun hσ => ?_, fun hσ => ?_⟩
    · rw [Pi.single_eq_of_ne (fun e => hσ (P.σ.injective e)), add_zero] at this
      split_ifs at this <;> constructor <;> linarith [this.1, this.2]
    · subst hσ
      simp only [hf, ↓reduceIte, Pi.single_eq_same] at this
      push_cast at this
      constructor <;> linarith [this.1, this.2]
  · intro hv ν
    obtain ⟨σ, rfl⟩ : ∃ σ, ν = P.σ σ := ⟨P.σ.symm ν, (Equiv.apply_symm_apply _ _).symm⟩
    rw [Pi.add_apply, intP_apply_σ]
    by_cases hσ : σ = μ
    · subst hσ
      simp only [hf, ↓reduceIte, Pi.single_eq_same]
      push_cast
      constructor <;> linarith [((hv σ).2 rfl).1, ((hv σ).2 rfl).2]
    · rw [Pi.single_eq_of_ne (fun e => hσ (P.σ.injective e)), add_zero]
      have h1 := (hv σ).1 hσ
      split_ifs <;> constructor <;> linarith [h1.1, h1.2]

lemma inP_intP_neg {h : ℕ} {μ : Fin 4} (hf : P.neg μ = true) (v : Fin 4 → ℤ) :
    AxialReference.InP h (P.σ μ) (P.intP v + Pi.single (P.σ μ) ((2 * h + 1 : ℕ) : ℤ)) ↔ AxialReference.InM h v := by
  constructor
  · intro hv σ
    have := hv (P.σ σ)
    rw [Pi.add_apply, intP_apply_σ] at this
    by_cases hσ : σ = μ
    · subst hσ
      have h2 := this.2 rfl
      simp only [hf, ↓reduceIte, Pi.single_eq_same] at h2
      push_cast at h2
      constructor <;> linarith [h2.1, h2.2]
    · have h1 := this.1 (fun e => hσ (P.σ.injective e))
      rw [Pi.single_eq_of_ne (fun e => hσ (P.σ.injective e)), add_zero] at h1
      split_ifs at h1 <;> constructor <;> linarith [h1.1, h1.2]
  · intro hv ν
    obtain ⟨σ, rfl⟩ : ∃ σ, ν = P.σ σ := ⟨P.σ.symm ν, (Equiv.apply_symm_apply _ _).symm⟩
    rw [Pi.add_apply, intP_apply_σ]
    refine ⟨fun hσ => ?_, fun hσ => ?_⟩
    · have hσ' : σ ≠ μ := fun e => hσ (by rw [e])
      rw [Pi.single_eq_of_ne hσ, add_zero]
      split_ifs <;> constructor <;> linarith [(hv σ).1, (hv σ).2]
    · have hσ' : σ = μ := P.σ.injective hσ
      subst hσ'
      simp only [hf, ↓reduceIte, Pi.single_eq_same]
      push_cast
      constructor <;> linarith [(hv σ).1, (hv σ).2]

/-- The first end of the image of the bond `(y, μ)` of the blocks: `Py + t`, or `cNeg` if `μ` is reflected. -/
def cImg [NeZero n] (t y : Site n) (μ : Fin 4) (h : ℕ) : Site n :=
  if P.neg μ then P.cNeg t y μ h else P.apply y + t

/-- **The box of the image of a bond is the image of its box**: `rx ∈ B(rc̃₋) ∪ B(rc̃₊)` if and only if
`x ∈ B(c̃₋) ∪ B(c̃₊)` (the two blocks exchanged when `μ` is reflected). -/
lemma inBoxB_iso [NeZero n] {h : ℕ} (hn : 4 * h + 2 ≤ n) (t y : Site n) (μ : Fin 4) (x : Site n) :
    RelativeAverage.InBoxB (P.cImg t y μ h) h (P.σ μ) (P.apply x + t) ↔ RelativeAverage.InBoxB y h μ x := by
  rw [inBoxB_iff_ofs hn, inBoxB_iff_ofs hn]
  by_cases hf : P.neg μ = true
  · have hc : P.cImg t y μ h = P.cNeg t y μ h := by simp only [cImg, hf, ↓reduceIte]
    have hofs : ∀ v, ofs (P.cNeg t y μ h) (P.intP v + Pi.single (P.σ μ) ((2 * h + 1 : ℕ) : ℤ)) =
        P.apply (ofs y v) + t := fun v => by
      have hv : Pi.single (P.σ μ) (-((2 * h + 1 : ℕ) : ℤ)) +
          (P.intP v + Pi.single (P.σ μ) ((2 * h + 1 : ℕ) : ℤ)) = P.intP v := by
        funext ν
        simp only [Pi.add_apply]
        by_cases hν : ν = P.σ μ
        · subst hν; simp only [Pi.single_eq_same]; ring
        · simp [Pi.single_eq_of_ne hν]
      unfold cNeg
      rw [ofs_ofs, hv, P.apply_ofs, ofs_add_right]
    rw [hc]
    constructor
    · rintro ⟨v', hv', hx⟩
      refine ⟨P.intPinv (v' - Pi.single (P.σ μ) ((2 * h + 1 : ℕ) : ℤ)), ?_, ?_⟩
      · have e : P.intP (P.intPinv (v' - Pi.single (P.σ μ) ((2 * h + 1 : ℕ) : ℤ))) +
            Pi.single (P.σ μ) ((2 * h + 1 : ℕ) : ℤ) = v' := by rw [intP_intPinv, sub_add_cancel]
        rcases hv' with hv' | hv'
        · right; rw [← P.inM_intP_neg hf, e]; exact hv'
        · left; rw [← P.inP_intP_neg hf, e]; exact hv'
      · have e : v' = P.intP (P.intPinv (v' - Pi.single (P.σ μ) ((2 * h + 1 : ℕ) : ℤ))) +
            Pi.single (P.σ μ) ((2 * h + 1 : ℕ) : ℤ) := by rw [intP_intPinv, sub_add_cancel]
        rw [e, hofs] at hx
        exact (P.siteEquiv t).injective hx
    · rintro ⟨v, hv, rfl⟩
      refine ⟨P.intP v + Pi.single (P.σ μ) ((2 * h + 1 : ℕ) : ℤ), ?_, hofs v⟩
      rcases hv with hv | hv
      · right; exact (P.inP_intP_neg hf v).2 hv
      · left; exact (P.inM_intP_neg hf v).2 hv
  · have hf' : P.neg μ = false := by simpa using hf
    have hc : P.cImg t y μ h = P.apply y + t := by simp only [cImg, hf', Bool.false_eq_true, ↓reduceIte]
    have hofs : ∀ v, ofs (P.apply y + t) (P.intP v) = P.apply (ofs y v) + t := fun v => by
      rw [P.apply_ofs, ofs_add_right]
    rw [hc]
    constructor
    · rintro ⟨v', hv', hx⟩
      refine ⟨P.intPinv v', ?_, ?_⟩
      · rcases hv' with hv' | hv'
        · left; rw [← P.inM_intP, intP_intPinv]; exact hv'
        · right; rw [← P.inP_intP_pos hf', intP_intPinv]; exact hv'
      · rw [← P.intP_intPinv v', hofs] at hx
        exact (P.siteEquiv t).injective hx
    · rintro ⟨v, hv, rfl⟩
      refine ⟨P.intP v, ?_, hofs v⟩
      rcases hv with hv | hv
      · left; exact (P.inM_intP v).2 hv
      · right; exact (P.inP_intP_pos hf' v).2 hv

/-- **The bonds of the box of the image are the images of the bonds of the box**. -/
lemma boxBond_iso [NeZero n] {h : ℕ} (hn : 4 * h + 2 ≤ n) (t y : Site n) (μ : Fin 4) (b : Fin 4 × Site n) :
    RelativeAverage.BoxBond (P.cImg t y μ h) h (P.σ μ) (P.bondImg t b).1 (P.bondImg t b).2 ↔
      RelativeAverage.BoxBond y h μ b.1 b.2 := by
  show RelativeAverage.InBoxB (P.cImg t y μ h) h (P.σ μ) (P.bondImg t b).2 ∧
      RelativeAverage.InBoxB (P.cImg t y μ h) h (P.σ μ) ((P.bondImg t b).2 + unit n (P.bondImg t b).1) ↔
    RelativeAverage.InBoxB y h μ b.2 ∧ RelativeAverage.InBoxB y h μ (b.2 + unit n b.1)
  rcases P.bondImg_ends t b with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, h1, P.inBoxB_iso hn, P.inBoxB_iso hn]
  · rw [h2, h1, P.inBoxB_iso hn, P.inBoxB_iso hn, and_comm]

/-! ### `(1/i)log𝓜` at one bond near `0` -/

/-- **`(1/i)log𝓜` at a bond in a direction which is not reflected is transported** near `B = 0`
(`siteFactor_config` at both ends, `avgM_config`). -/
theorem relLog_config [NeZero n] (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = false)
    (hb : P.BondIso t V y μ h) :
    ∀ᶠ B in nhds (0 : Form1 N n),
      relLog (P.config t V) (RetainedUnit.isoForm P t V B) (P.apply y + t) (P.σ μ) h = relLog V B y μ h := by
  filter_upwards [P.siteFactor_config t y V h hb.good0 hb.good0',
    P.siteFactor_config t (cPlus y μ h) V h hb.good1 hb.good1'] with B h0 h1
  unfold relLog relAvg
  rw [P.cPlus_iso t y μ h hf, h0, h1, ← moveC_config, P.avgM_config t y (moveC V B) μ h hf,
    P.avgM_config t y V μ h hf]

/-- **`(1/i)log𝓜` at a bond in a reflected direction**: near `B = 0`,
`(1/i)log𝓜_{rV}(B')(c') = -Ad_{M(V)(c)⁻¹}(1/i)log𝓜_V(B)(c)` (the site factors of the two ends exchanged,
`M(r(e^{iB}V))(c') = M(e^{iB}V)(c)⁻¹` with the loops of `c'` within `¼` near `0`, so that `𝓜' = M⁻¹𝓜⁻¹M`; `LogM_conj`,
`LogM_inv` with `𝓜` within `¼` of `id` near `0`). -/
theorem relLog_config_neg [NeZero n] (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = true)
    (hb : P.BondIso t V y μ h) :
    ∀ᶠ B in nhds (0 : Form1 N n),
      relLog (P.config t V) (RetainedUnit.isoForm P t V B) (P.cNeg t y μ h) (P.σ μ) h =
        -Ad (avgM V y μ h)⁻¹ (relLog V B y μ h) := by
  have hfam : ∀ ν z, AnalyticAt ℂ (fun B : Form1 N n =>
      (((moveC (P.config t V) (P.isoFormL t V B)) ν z : GLN) : Mat)) 0 := fun ν z =>
    (moveC_analyticAt (P.config t V) (P.isoFormL t V 0) ν z).comp ((P.isoFormL t V).analyticAt 0)
  have hzero : moveC (P.config t V) (P.isoFormL t V 0) = P.config t V := by rw [map_zero, moveC_zero]
  have hloops : ∀ᶠ B in nhds (0 : Form1 N n), ∀ x Γ Γ',
      ‖(((moveC (P.config t V) (P.isoFormL t V B)).hol (lpath (P.cNeg t y μ h) (P.σ μ) (2 * h + 1) (offP h)
        (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ < 1 / 4 := by
    simp only [Filter.eventually_all]
    intro x Γ Γ'
    have hc := (hol_analyticAt (fun B : Form1 N n => moveC (P.config t V) (P.isoFormL t V B)) hfam
      (lpath (P.cNeg t y μ h) (P.σ μ) (2 * h + 1) (offP h) (ordG h) x Γ Γ')).continuousAt
    refine ContinuousAt.eventually_lt (hc.sub continuousAt_const).norm continuousAt_const ?_
    simp only [hzero]
    exact hb.loops_neg hf x Γ Γ'
  have hR : ∀ᶠ B in nhds (0 : Form1 N n), ‖((relAvg V B y μ h : GLN) : Mat) - 1‖ < 1 / 4 := by
    have hc := (relAvg_differentiableAt_zero hb.good0 hb.good1 hb.loops).continuousAt
    refine ContinuousAt.eventually_lt (hc.sub continuousAt_const).norm continuousAt_const ?_
    simp only [relAvg_zero, Units.val_one, sub_self, norm_zero]
    norm_num
  have hM0 : avgM (P.config t V) (P.cNeg t y μ h) (P.σ μ) h = (avgM V y μ h)⁻¹ :=
    P.avgM_config_neg t y V μ h hf fun x Γ Γ' => (hb.loops_neg hf x Γ Γ').le
  filter_upwards [hloops, hR, P.siteFactor_config t y V h hb.good0 hb.good0',
    P.siteFactor_config t (cPlus y μ h) V h hb.good1 hb.good1'] with B hB hRB h0 h1
  rw [isoFormL_apply, ← moveC_config] at hB
  have hMB := P.avgM_config_neg t y (moveC V B) μ h hf fun x Γ Γ' => (hB x Γ Γ').le
  have h1' : siteFactor (P.config t V) (RetainedUnit.isoForm P t V B) (P.cNeg t y μ h) h =
      siteFactor V B (cPlus y μ h) h := by
    rw [← P.iso_cPlus_neg t y μ h hf]; exact h1
  have key : ∀ a b MB M : GLN, ((b⁻¹ * MB⁻¹ * a * M⁻¹⁻¹ : GLN) : Mat) =
      Ad M⁻¹ (((a⁻¹ * MB * b * M⁻¹)⁻¹ : GLN) : Mat) := by
    intro a b MB M
    rw [Ad, ← Units.val_mul, ← Units.val_mul]
    exact congrArg Units.val (by group)
  have hrel : ((relAvg (P.config t V) (RetainedUnit.isoForm P t V B) (P.cNeg t y μ h) (P.σ μ) h : GLN) : Mat) =
      Ad (avgM V y μ h)⁻¹ (((relAvg V B y μ h)⁻¹ : GLN) : Mat) := by
    unfold relAvg
    rw [P.cPlus_cNeg, h1', h0, ← moveC_config, hMB, hM0]
    exact key _ _ _ _
  unfold relLog
  rw [hrel, LogM_conj, LogM_inv hRB.le, Ad_neg, smul_neg, ← Ad_smul]

end SignedPerm

/-! ### L1: `Q` of a level and the composite `Q_j` -/

namespace SignedPerm

open AverageHolo LatticePaths MultiscaleAverages RelativeAverage

variable {N : ℕ} (P : SignedPerm) (h m k : ℕ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`Q` of a level is transported**: `Q(rV)(B') = (Q(V)B)'`, the transport on the left at `V` for `r = (P, Lt')` and
on the right at `M(V)` for `r' = (P, t')`, if the bonds `(Lz, κ)` satisfy the conditions `BondIso` (`Qlin_config`;
`Qlin_config_neg` at the reflected bonds, whose positive representatives start at `L(z')`, `M(V)(c) = avgM V c`). -/
theorem Qstep_config (j : ℕ) (hj : j < k) (t' : Site (nn h m k (j + 1))) (V : Config N (nn h m k j))
    (hb : ∀ (κ : Fin 4) (z : Site (nn h m k (j + 1))), P.BondIso (up h m k j t') V (up h m k j z) κ h)
    (B : Form1 N (nn h m k j)) :
    Qstep h m k j (P.config (up h m k j t') V) (RetainedUnit.isoForm P (up h m k j t') V B) =
      RetainedUnit.isoForm P t' (Mcfg h m k (fun _ => True) (fun W => LogM (W : Mat)) j V) (Qstep h m k j V B) := by
  have hL : ((2 * h + 1 : ℕ) : ℤ) = 2 * (h : ℤ) + 1 := by push_cast; ring
  funext κ' y'
  obtain ⟨κ, rfl⟩ : ∃ κ, κ' = P.σ κ := ⟨P.σ.symm κ', (Equiv.apply_symm_apply _ _).symm⟩
  simp only [Qstep_apply, RetainedUnit.isoForm, form, Equiv.symm_apply_apply]
  by_cases hf : P.neg κ = true
  · rw [if_pos hf]
    set z := P.inv (y' - t' + unit _ (P.σ κ)) with hzdef
    have hz : P.apply (up h m k j z) + up h m k j t' = up h m k j y' + (2 * h + 1) • unit _ (P.σ κ) := by
      rw [← P.up_applyP h m k j hj, ← LevelsBridge.up_add h m k j hj, hzdef, apply_inv',
        show y' - t' + unit _ (P.σ κ) + t' = y' + unit _ (P.σ κ) by abel, LevelsBridge.up_add h m k j hj,
        RetainedUnit.up_unit]
    have e2 : up h m k j y' = P.cNeg (up h m k j t') (up h m k j z) κ h := by
      unfold cNeg
      rw [hz, ofs_single, neg_smul, natCast_zsmul]
      abel
    have hM : Mcfg h m k (fun _ => True) (fun W => LogM (W : Mat)) j V κ z = avgM V (up h m k j z) κ h := by
      rw [avgM_eq_avgG]
      simp only [Mcfg]
      rw [hL]
    rw [e2, hM]
    exact P.Qlin_config_neg _ _ V κ h hf (hb κ z) B
  · rw [if_neg hf]
    have hf' : P.neg κ = false := by simpa using hf
    have e1 : up h m k j y' = P.apply (up h m k j (P.inv (y' - t'))) + up h m k j t' := by
      rw [← P.up_applyP h m k j hj, ← LevelsBridge.up_add h m k j hj, apply_inv', sub_add_cancel]
    rw [e1]
    exact P.Qlin_config _ _ V κ h hf' (hb κ _) B

/-- **The composite `Q_j` is transported**: for translations `t_j` of the levels with `Lt_{j+1} = t_j`,
`Q_j(r₀U)(A') = r_j(Q_j(U)A)` with the transport at `Mʲ(U)`, under the conditions of `Mpow_config` and `BondIso` at
the bonds `(Lz, κ)` of every level `j < J` (`Qstep_config`, `Mpow_config`, by induction). -/
theorem Qcomp_config (J : ℕ) (hJ : J ≤ k) (t : ∀ j, Site (nn h m k j))
    (ht : ∀ j < J, up h m k j (t (j + 1)) = t j) (U : Config N (nn h m k 0))
    (hloops : ∀ j < J, ∀ (κ' : Fin 4) (y' : Site (nn h m k (j + 1))), P.neg (P.σ.symm κ') = true →
      ∀ x Γ Γ', ‖(((Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j).hol
        (lpath (up h m k j y') κ' (2 * h + 1) (BlockPaths.offP h) (BlockPaths.ordG h) x Γ Γ') : GLN) : Mat) - 1‖ ≤
          1 / 4)
    (hb : ∀ j < J, ∀ (κ : Fin 4) (z : Site (nn h m k (j + 1))),
      P.BondIso (t j) (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j) (up h m k j z) κ h)
    (A : Form1 N (nn h m k 0)) :
    ∀ j ≤ J, Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j
        (RetainedUnit.isoForm P (t 0) U A) =
      RetainedUnit.isoForm P (t j) (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j A)
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := Qcomp_config J hJ t ht U hloops hb A j (by omega)
    rw [Qcomp_succ, Qcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply, ih,
      P.Mpow_config h m k J hJ t ht U hloops j (by omega)]
    have hbj := hb j (by omega)
    rw [← ht j (by omega)] at hbj ⊢
    exact P.Qstep_config h m k j (by omega) (t (j + 1)) _ hbj _

/-! ### L1′: the transports on the cones below a bond -/

/-- **`M` at one bond is transported** (`Mcfg_config` at a single bond: the loops only at this bond). -/
theorem Mcfg_config_at (j : ℕ) (hj : j < k) (t' : Site (nn h m k (j + 1))) (V : Config N (nn h m k j))
    (κ' : Fin 4) (y' : Site (nn h m k (j + 1)))
    (hloop : P.neg (P.σ.symm κ') = true → ∀ x Γ Γ', ‖(((P.config (up h m k j t') V).hol (lpath (up h m k j y') κ'
      (2 * h + 1) (BlockPaths.offP h) (BlockPaths.ordG h) x Γ Γ') : GLN) : Mat) - 1‖ ≤ 1 / 4) :
    Mcfg h m k (fun _ => True) (fun W => LogM (W : Mat)) j (P.config (up h m k j t') V) κ' y' =
      P.config t' (Mcfg h m k (fun _ => True) (fun W => LogM (W : Mat)) j V) κ' y' := by
  have hL : ((2 * h + 1 : ℕ) : ℤ) = 2 * (h : ℤ) + 1 := by push_cast; ring
  obtain ⟨κ, rfl⟩ : ∃ κ, κ' = P.σ κ := ⟨P.σ.symm κ', (Equiv.apply_symm_apply _ _).symm⟩
  simp only [config, Mcfg, Equiv.symm_apply_apply]
  by_cases hf : P.neg κ = true
  · rw [if_pos hf]
    have hP := P.avgG_config (fun _ => True) (fun W => LogM (W : Mat)) (up h m k j t')
      (up h m k j (P.inv (y' + unit _ (P.σ κ) - t'))) V κ h (2 * h + 1)
    rw [if_pos hf] at hP
    have e2 : P.apply (up h m k j (P.inv (y' + unit _ (P.σ κ) - t'))) + up h m k j t' =
        ofs (up h m k j y') (Pi.single (P.σ κ) ((2 * h + 1 : ℕ) : ℤ)) := by
      rw [← P.up_applyP h m k j hj, ← LevelsBridge.up_add h m k j hj, apply_inv', sub_add_cancel,
        LevelsBridge.up_add h m k j hj, RetainedUnit.up_unit, ofs_single, natCast_zsmul]
    have hl := hloop (by rw [Equiv.symm_apply_apply]; exact hf)
    rw [e2, ← hL, avgG_neg_log _ _ _ _ hl, hL] at hP
    rw [← hP, inv_inv]
  · rw [if_neg hf]
    have hP := P.avgG_config (fun _ => True) (fun W => LogM (W : Mat)) (up h m k j t')
      (up h m k j (P.inv (y' - t'))) V κ h (2 * h + 1)
    rw [if_neg hf] at hP
    have e1 : up h m k j y' = P.apply (up h m k j (P.inv (y' - t'))) + up h m k j t' := by
      rw [← P.up_applyP h m k j hj, ← LevelsBridge.up_add h m k j hj, apply_inv', sub_add_cancel]
    rw [e1]
    exact hP

/-- **The cone condition of the transport of the levels** at a bond `(κ', y')` of the level `j` of the transported
side: at every bond of the cone below it the loops of the reflected bonds of `r_l Mˡ(U)` are within `¼`. -/
def ConeM (U : Config N (nn h m k 0)) (t : ∀ j, Site (nn h m k j)) : (j : ℕ) → Fin 4 → Site (nn h m k j) → Prop
  | 0, _, _ => True
  | j + 1, κ', y' => (P.neg (P.σ.symm κ') = true → ∀ x Γ Γ',
      ‖(((P.config (t j) (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j)).hol (lpath (up h m k j y') κ'
        (2 * h + 1) (BlockPaths.offP h) (BlockPaths.ordG h) x Γ Γ') : GLN) : Mat) - 1‖ ≤ 1 / 4) ∧
      ∀ ν z, RelativeAverage.BoxBond (up h m k j y') h κ' ν z → ConeM U t j ν z

/-- **The levels are transported on the cones**: `Mʲ(r₀U) = r_jMʲ(U)` at every bond whose cone satisfies `ConeM`
(`avgM_local`, `Mcfg_config_at`, by induction). -/
theorem Mpow_config_at (hn : ∀ l, 4 * h + 2 ≤ nn h m k l) (J : ℕ) (hJ : J ≤ k) (t : ∀ j, Site (nn h m k j))
    (ht : ∀ j < J, up h m k j (t (j + 1)) = t j) (U : Config N (nn h m k 0)) :
    ∀ j ≤ J, ∀ κ' y', P.ConeM h m k U t j κ' y' →
      Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j κ' y' =
        P.config (t j) (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j) κ' y' := by
  intro j
  induction j with
  | zero => intro _ κ' y' _; rfl
  | succ j ih =>
    intro hj κ' y' hc
    obtain ⟨hloop, hbox⟩ := hc
    show Mcfg h m k (fun _ => True) (fun W => LogM (W : Mat)) j
        (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j) κ' y' =
      P.config (t (j + 1)) (Mcfg h m k (fun _ => True) (fun W => LogM (W : Mat)) j
        (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j)) κ' y'
    have hloc : avgM (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j) (up h m k j y') κ' h =
        avgM (P.config (t j) (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j)) (up h m k j y') κ' h := by
      refine RelativeAverage.avgM_local (hn j) fun ν z h1 h2 => ?_
      exact ih (by omega) ν z (hbox ν z ⟨h1, h2⟩)
    rw [MultiscaleAverages.Mcfg_LogM, hloc, ← MultiscaleAverages.Mcfg_LogM]
    rw [← ht j (by omega)] at hloop ⊢
    exact P.Mcfg_config_at h m k j (by omega) (t (j + 1)) _ κ' y' hloop

/-- The first end at the level of the preimage of a bond `(σκ, y')`: the positive representative of `r⁻¹` of it. -/
def preB {n' : ℕ} [NeZero n'] (t' : Site n') (κ : Fin 4) (y' : Site n') : Site n' :=
  if P.neg κ then P.inv (y' - t' + unit n' (P.σ κ)) else P.inv (y' - t')

/-- **`Q` of a level at one bond is transported** (`Qstep_config` at a single bond, `BondIso` at its preimage). -/
theorem Qstep_config_at (j : ℕ) (hj : j < k) (t' : Site (nn h m k (j + 1))) (V : Config N (nn h m k j))
    (κ : Fin 4) (y' : Site (nn h m k (j + 1)))
    (hb : P.BondIso (up h m k j t') V (up h m k j (P.preB t' κ y')) κ h) (B : Form1 N (nn h m k j)) :
    Qstep h m k j (P.config (up h m k j t') V) (RetainedUnit.isoForm P (up h m k j t') V B) (P.σ κ) y' =
      RetainedUnit.isoForm P t' (Mcfg h m k (fun _ => True) (fun W => LogM (W : Mat)) j V)
        (Qstep h m k j V B) (P.σ κ) y' := by
  have hL : ((2 * h + 1 : ℕ) : ℤ) = 2 * (h : ℤ) + 1 := by push_cast; ring
  simp only [Qstep_apply, RetainedUnit.isoForm, form, Equiv.symm_apply_apply]
  by_cases hf : P.neg κ = true
  · rw [if_pos hf]
    have hpre : P.preB t' κ y' = P.inv (y' - t' + unit _ (P.σ κ)) := by simp only [preB, hf, ↓reduceIte]
    rw [hpre] at hb
    set z := P.inv (y' - t' + unit _ (P.σ κ)) with hzdef
    have hz : P.apply (up h m k j z) + up h m k j t' = up h m k j y' + (2 * h + 1) • unit _ (P.σ κ) := by
      rw [← P.up_applyP h m k j hj, ← LevelsBridge.up_add h m k j hj, hzdef, apply_inv',
        show y' - t' + unit _ (P.σ κ) + t' = y' + unit _ (P.σ κ) by abel, LevelsBridge.up_add h m k j hj,
        RetainedUnit.up_unit]
    have e2 : up h m k j y' = P.cNeg (up h m k j t') (up h m k j z) κ h := by
      unfold cNeg
      rw [hz, ofs_single, neg_smul, natCast_zsmul]
      abel
    have hM : Mcfg h m k (fun _ => True) (fun W => LogM (W : Mat)) j V κ z = avgM V (up h m k j z) κ h := by
      rw [avgM_eq_avgG]
      simp only [Mcfg]
      rw [hL]
    rw [e2, hM]
    exact P.Qlin_config_neg _ _ V κ h hf hb B
  · rw [if_neg hf]
    have hf' : P.neg κ = false := by simpa using hf
    have hpre : P.preB t' κ y' = P.inv (y' - t') := by simp only [preB, hf', Bool.false_eq_true, ↓reduceIte]
    rw [hpre] at hb
    have e1 : up h m k j y' = P.apply (up h m k j (P.inv (y' - t'))) + up h m k j t' := by
      rw [← P.up_applyP h m k j hj, ← LevelsBridge.up_add h m k j hj, apply_inv', sub_add_cancel]
    rw [e1]
    exact P.Qlin_config _ _ V κ h hf' hb B

/-- **The cone condition of the transport of the averages of `1`-forms** at a bond `(κ', y')` of the level `j` of the
transported side: `BondIso` at the preimage of every bond of the cone, and `ConeM` at the bonds of its boxes. -/
def ConeQ (U : Config N (nn h m k 0)) (t : ∀ j, Site (nn h m k j)) : (j : ℕ) → Fin 4 → Site (nn h m k j) → Prop
  | 0, _, _ => True
  | j + 1, κ', y' => P.BondIso (t j) (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up h m k j (P.preB (t (j + 1)) (P.σ.symm κ') y')) (P.σ.symm κ') h ∧
      (∀ ν z, RelativeAverage.BoxBond (up h m k j y') h κ' ν z → P.ConeM h m k U t j ν z) ∧
      ∀ ν z, RelativeAverage.BoxBond (up h m k j y') h κ' ν z → ConeQ U t j ν z

open scoped Classical in
/-- **`Q_j` is transported on the cones**: `Q_j(r₀U)(A')(κ', y') = (r_j(Q_j(U)A))(κ', y')` under `ConeQ`
(`Qlin_restrict`, `relLog_fun_local` with `Mpow_config_at`, `Qstep_config_at`, by induction). -/
theorem Qcomp_config_at (hn : ∀ l, 4 * h + 2 ≤ nn h m k l) (J : ℕ) (hJ : J ≤ k) (t : ∀ j, Site (nn h m k j))
    (ht : ∀ j < J, up h m k j (t (j + 1)) = t j) (U : Config N (nn h m k 0)) (A : Form1 N (nn h m k 0)) :
    ∀ j ≤ J, ∀ κ' y', P.ConeQ h m k U t j κ' y' →
      Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j (RetainedUnit.isoForm P (t 0) U A)
          κ' y' =
        RetainedUnit.isoForm P (t j) (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j)
          (Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j A) κ' y'
  | 0, _, _, _, _ => rfl
  | j + 1, hj, κ', y', hc => by
    obtain ⟨hb, hM, hQ⟩ := hc
    have ih := Qcomp_config_at hn J hJ t ht U A j (by omega)
    set V := Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j with hV
    set Y := Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j A with hY
    show Qlin (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j) (up h m k j y') κ' h
        (Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j
          (RetainedUnit.isoForm P (t 0) U A)) = _
    have hf : (fun B' => relLog (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j) B'
        (up h m k j y') κ' h) = (fun B' => relLog (P.config (t j) V) B' (up h m k j y') κ' h) :=
      relLog_fun_local (hn j) fun ν z h1 h2 =>
        P.Mpow_config_at h m k hn J hJ t ht U j (by omega) ν z (hM ν z ⟨h1, h2⟩)
    have hQl : Qlin (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j) (up h m k j y') κ' h =
        Qlin (P.config (t j) V) (up h m k j y') κ' h := by
      unfold Qlin; rw [hf]
    have hr : restrictF (Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j
        (RetainedUnit.isoForm P (t 0) U A)) (InBoxB (up h m k j y') h κ') =
        restrictF (RetainedUnit.isoForm P (t j) V Y) (InBoxB (up h m k j y') h κ') := by
      funext ν z
      simp only [restrictF]
      split_ifs with hz
      · exact ih ν z (hQ ν z hz)
      · rfl
    rw [LocalLevels.Qlin_restrict (hn j), hQl, hr, ← LocalLevels.Qlin_restrict (hn j)]
    obtain ⟨κ, rfl⟩ : ∃ κ, κ' = P.σ κ := ⟨P.σ.symm κ', (Equiv.apply_symm_apply _ _).symm⟩
    rw [Equiv.symm_apply_apply] at hb
    rw [← ht j (by omega)] at hb ⊢
    exact P.Qstep_config_at h m k j (by omega) (t (j + 1)) V κ y' hb Y

/-- **The cone condition of the transport of the averages of `0`-forms** at a site `y'` of the level `j` of the
transported side: the transports from the preimage of the centre are good at `Mʲ(U)` and from the centre at
`r_jMʲ(U)`, `ConeM` at the bonds of the block of the centre, recursively at the points of the block. -/
def ConeQp (U : Config N (nn h m k 0)) (t : ∀ j, Site (nn h m k j)) : (j : ℕ) → Site (nn h m k j) → Prop
  | 0, _ => True
  | j + 1, y' => (GoodAt (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up h m k j (P.inv (y' - t (j + 1)))) h ∧
      GoodAt (P.config (t j) (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j))
        (P.apply (up h m k j (P.inv (y' - t (j + 1)))) + t j) h) ∧
      (∀ ν z, AxialReference.Bm (up h m k j y') h z → AxialReference.Bm (up h m k j y') h (z + unit _ ν) →
        P.ConeM h m k U t j ν z) ∧
      ∀ x : BlockPaths.Pts h, ConeQp U t j (ofs (up h m k j y') (BlockPaths.offP h x))

/-- The centre of the box of the image of a bond of the level `j + 1`. -/
lemma up_bondImg (j : ℕ) (hj : j < k) (t' : Site (nn h m k (j + 1))) (κ : Fin 4) (z : Site (nn h m k (j + 1))) :
    up h m k j (P.bondImg t' (κ, z)).2 = P.cImg (up h m k j t') (up h m k j z) κ h := by
  by_cases hf : P.neg κ = true
  · simp only [bondImg, hf, ↓reduceIte, cImg]
    unfold cNeg
    rw [sub_eq_add_neg, LevelsBridge.up_add h m k j hj, up_neg' h m k j hj, RetainedUnit.up_unit,
      LevelsBridge.up_add h m k j hj, P.up_applyP h m k j hj, ofs_single, neg_smul, natCast_zsmul]
  · simp only [bondImg, hf, Bool.false_eq_true, ↓reduceIte, cImg]
    rw [LevelsBridge.up_add h m k j hj, P.up_applyP h m k j hj]

end SignedPerm

/-! ### L5: the second order of the averages near `0` -/

namespace SignedPerm

open AverageHolo LatticePaths MultiscaleAverages RelativeAverage

attribute [local instance] Classical.propDecidable

variable {N : ℕ} (P : SignedPerm) (h m k : ℕ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **`B^{(j)}` is transported near `0` on a cone family**: for `B₀` near `0`,
`B^{(j)}(r₀U; B₀')` at the image of a bond of the family is the transport at `Mʲ(U)` of `B^{(j)}(U; B₀)` there, when the
family is closed, `(1/i)log𝓜` is analytic at its boxes at `U`, `BondIso` holds at them, and `ConeM` at the images of the
bonds of the boxes (`relLog_restrict`, `relLog_fun_local` with `Mpow_config_at`, `boxBond_iso`, `relLog_config`,
`relLog_config_neg`, the restrictions tending to `0` by analyticity; by induction). -/
theorem Bseq_config_eventually (hn : ∀ l, 4 * h + 2 ≤ nn h m k l) (J : ℕ) (hJ : J ≤ k) (t : ∀ j, Site (nn h m k j))
    (ht : ∀ j < J, up h m k j (t (j + 1)) = t j) (U : Config N (nn h m k 0))
    (Fam : ∀ l, Set (Fin 4 × Site (nn h m k l))) (hcl : LocalLevels.ConeClosed h m k Fam J)
    (han : ∀ l < J, ∀ κ z, (κ, z) ∈ Fam (l + 1) →
      LocalLevels.AnAt (Mpow h m k (fun _ => True) logM U l) (up h m k l z) κ h)
    (hbond : ∀ l < J, ∀ κ z, (κ, z) ∈ Fam (l + 1) →
      P.BondIso (t l) (Mpow h m k (fun _ => True) logM U l) (up h m k l z) κ h)
    (hM : ∀ l < J, ∀ κ z, (κ, z) ∈ Fam (l + 1) → ∀ b : Fin 4 × Site (nn h m k l),
      BoxBond (up h m k l z) h κ b.1 b.2 → P.ConeM h m k U t l (P.bondImg (t l) b).1 (P.bondImg (t l) b).2) :
    ∀ j ≤ J, ∀ κ z, (κ, z) ∈ Fam j → ∀ᶠ B0 in nhds (0 : Form1 N (nn h m k 0)),
      PairConcrete.Bseq h m k (fun _ => True) logM (P.config (t 0) U) (RetainedUnit.isoForm P (t 0) U B0) j
          (P.bondImg (t j) (κ, z)).1 (P.bondImg (t j) (κ, z)).2 =
        RetainedUnit.isoForm P (t j) (Mpow h m k (fun _ => True) logM U j)
          (PairConcrete.Bseq h m k (fun _ => True) logM U B0 j) (P.bondImg (t j) (κ, z)).1 (P.bondImg (t j) (κ, z)).2 := by
  intro j
  induction j with
  | zero => intro _ κ z _; exact Filter.Eventually.of_forall fun B0 => rfl
  | succ j ih =>
    intro hj κ z hz
    have hn' := hn j
    set V := Mpow h m k (fun _ => True) logM U j with hV
    have hb := hbond j (by omega) κ z hz
    have hFam : ∀ ρ w, BoxBond (up h m k j z) h κ ρ w → (ρ, w) ∈ Fam j :=
      fun ρ w hw => hcl j (by omega) κ z hz ρ w hw.1 hw.2
    have hBan := LocalLevels.Bseq_comp_analyticAt h m k (fun _ => True) logM U Fam J hJ hcl han
    have htend := LocalLevels.restrictF_Bseq_tendsto h m k U j (up h m k j z) κ
      (fun ρ w h1 h2 => hBan j (by omega) ρ w (hFam ρ w ⟨h1, h2⟩))
    have hIH : ∀ᶠ B0 in nhds (0 : Form1 N (nn h m k 0)), ∀ b : Fin 4 × Site (nn h m k j),
        BoxBond (up h m k j z) h κ b.1 b.2 →
        PairConcrete.Bseq h m k (fun _ => True) logM (P.config (t 0) U) (RetainedUnit.isoForm P (t 0) U B0) j
            (P.bondImg (t j) b).1 (P.bondImg (t j) b).2 =
          RetainedUnit.isoForm P (t j) V (PairConcrete.Bseq h m k (fun _ => True) logM U B0 j)
            (P.bondImg (t j) b).1 (P.bondImg (t j) b).2 := by
      refine Filter.eventually_all.2 fun b => ?_
      by_cases hbb : BoxBond (up h m k j z) h κ b.1 b.2
      · filter_upwards [ih (by omega) b.1 b.2 (hFam b.1 b.2 hbb)] with B0 hB0 _
        exact hB0
      · exact Filter.Eventually.of_forall fun B0 h' => absurd h' hbb
    have hstep : ∀ᶠ B0 in nhds (0 : Form1 N (nn h m k 0)),
        relLog (P.config (t j) V) (RetainedUnit.isoForm P (t j) V
          (restrictF (PairConcrete.Bseq h m k (fun _ => True) logM U B0 j) (InBoxB (up h m k j z) h κ)))
          (P.cImg (t j) (up h m k j z) κ h) (P.σ κ) h =
        if P.neg κ then -Ad (avgM V (up h m k j z) κ h)⁻¹ (relLog V
          (restrictF (PairConcrete.Bseq h m k (fun _ => True) logM U B0 j) (InBoxB (up h m k j z) h κ))
            (up h m k j z) κ h)
        else relLog V (restrictF (PairConcrete.Bseq h m k (fun _ => True) logM U B0 j) (InBoxB (up h m k j z) h κ))
          (up h m k j z) κ h := by
      by_cases hf : P.neg κ = true
      · simp only [cImg, hf, ↓reduceIte]
        exact htend.eventually (P.relLog_config_neg (t j) (up h m k j z) V κ h hf hb)
      · have hf' : P.neg κ = false := by simpa using hf
        simp only [cImg, hf', Bool.false_eq_true, ↓reduceIte]
        exact htend.eventually (P.relLog_config (t j) (up h m k j z) V κ h hf' hb)
    filter_upwards [hIH, hstep] with B0 hI hS
    have hfst : (P.bondImg (t (j + 1)) (κ, z)).1 = P.σ κ := by unfold bondImg; split_ifs <;> rfl
    have hup : up h m k j (P.bondImg (t (j + 1)) (κ, z)).2 = P.cImg (t j) (up h m k j z) κ h := by
      rw [P.up_bondImg h m k j (by omega), ht j (by omega)]
    set c' := P.cImg (t j) (up h m k j z) κ h with hc'
    have hVV : ∀ ν w, (AxialReference.Bm c' h w ∨ AxialReference.Bp c' h (P.σ κ) w) →
        (AxialReference.Bm c' h (w + unit _ ν) ∨ AxialReference.Bp c' h (P.σ κ) (w + unit _ ν)) →
        Mpow h m k (fun _ => True) logM (P.config (t 0) U) j ν w = P.config (t j) V ν w := by
      intro ν w h1 h2
      obtain ⟨b, hb'⟩ := (P.bondEquiv (t j)).surjective (ν, w)
      have e : P.bondImg (t j) b = (ν, w) := hb'
      have hbb : BoxBond (up h m k j z) h κ b.1 b.2 :=
        (P.boxBond_iso hn' (t j) (up h m k j z) κ b).1 (by rw [e]; exact ⟨h1, h2⟩)
      have hc := P.Mpow_config_at h m k hn J hJ t ht U j (by omega) _ _ (hM j (by omega) κ z hz b hbb)
      rw [e] at hc
      exact hc
    have hr : restrictF (PairConcrete.Bseq h m k (fun _ => True) logM (P.config (t 0) U)
        (RetainedUnit.isoForm P (t 0) U B0) j) (InBoxB c' h (P.σ κ)) =
        restrictF (RetainedUnit.isoForm P (t j) V
          (restrictF (PairConcrete.Bseq h m k (fun _ => True) logM U B0 j) (InBoxB (up h m k j z) h κ)))
          (InBoxB c' h (P.σ κ)) := by
      funext ν w
      simp only [restrictF]
      split_ifs with hw
      · obtain ⟨b, hb'⟩ := (P.bondEquiv (t j)).surjective (ν, w)
        have e : P.bondImg (t j) b = (ν, w) := hb'
        have hbb : BoxBond (up h m k j z) h κ b.1 b.2 :=
          (P.boxBond_iso hn' (t j) (up h m k j z) κ b).1 (by rw [e]; exact hw)
        have h1 := hI b hbb
        have e1 := P.isoForm_at_bondImg (t j) V (PairConcrete.Bseq h m k (fun _ => True) logM U B0 j) b
        have e2 := P.isoForm_at_bondImg (t j) V
          (restrictF (PairConcrete.Bseq h m k (fun _ => True) logM U B0 j) (InBoxB (up h m k j z) h κ)) b
        rw [e] at h1 e1 e2
        rw [h1, e1, e2, RelativeAverage.restrictF_box_apply _ hbb]
      · rfl
    rw [P.isoForm_at_bondImg]
    show relLog (Mpow h m k (fun _ => True) logM (P.config (t 0) U) j)
        (PairConcrete.Bseq h m k (fun _ => True) logM (P.config (t 0) U) (RetainedUnit.isoForm P (t 0) U B0) j)
        (up h m k j (P.bondImg (t (j + 1)) (κ, z)).2) (P.bondImg (t (j + 1)) (κ, z)).1 h =
      if P.neg κ then -Ad (Mcfg h m k (fun _ => True) logM j V κ z)⁻¹
        (relLog V (PairConcrete.Bseq h m k (fun _ => True) logM U B0 j) (up h m k j z) κ h)
      else relLog V (PairConcrete.Bseq h m k (fun _ => True) logM U B0 j) (up h m k j z) κ h
    rw [hup, hfst, congrFun (relLog_fun_local hn' hVV), LocalLevels.relLog_restrict hn', hr,
      ← LocalLevels.relLog_restrict hn', hS, MultiscaleAverages.Mcfg_LogM, ← LocalLevels.relLog_restrict hn']

end SignedPerm

/-! ### L0: the layers under the isometries; `Q` of a sequence -/

namespace SignedPerm

open AverageHolo LatticePaths MultiscaleAverages RelativeAverage Lattices SequenceAverages RetainedGauge
  SequenceIndex

variable {N : ℕ} (P : SignedPerm)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The pairing of the `1`-forms is invariant under the transport** (the bonds permuted by `bondEquiv`, the value
at a reflected bond conjugated and negated: `tr((-Ad_gX)(-Ad_gY)) = tr(XY)`). -/
lemma pairForm1_isoForm {n : ℕ} [NeZero n] (t : Site n) (V : Config N n) (a : ℂ) (A B : Form1 N n) :
    ConcretePairing.pairForm1 a (RetainedUnit.isoForm P t V A) (RetainedUnit.isoForm P t V B) =
      ConcretePairing.pairForm1 a A B := by
  have key : ∀ b : Fin 4 × Site n, a ^ 4 * ntr (A b.1 b.2 * B b.1 b.2) =
      a ^ 4 * ntr (RetainedUnit.isoForm P t V A (P.bondEquiv t b).1 (P.bondEquiv t b).2 *
        RetainedUnit.isoForm P t V B (P.bondEquiv t b).1 (P.bondEquiv t b).2) := by
    intro b
    show _ = a ^ 4 * ntr (RetainedUnit.isoForm P t V A (P.bondImg t b).1 (P.bondImg t b).2 *
      RetainedUnit.isoForm P t V B (P.bondImg t b).1 (P.bondImg t b).2)
    rw [P.isoForm_at_bondImg, P.isoForm_at_bondImg]
    split_ifs
    · rw [neg_mul_neg, SFCov.ntr_Ad_Ad]
    · rfl
  rw [ConcretePairing.pairForm1_apply', ConcretePairing.pairForm1_apply']
  simp only [ConcretePairing.wpair_apply]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (P.bondEquiv t) _ _ key).symm

/-- A bond of a level is a bond of the layers if and only if one end lies in `Ω_j` and neither in `Ω_{j+1}`. -/
lemma isLB_iff (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (b : Fin 4 × Site (nn (hS S) S.mT S.k j)) :
    IsLayerBond S (j, levelPoint S j b.2, b.1) ↔
      ((levelPoint S j b.2 ∈ S.Ω j ∨ levelPoint S j (b.2 + unit _ b.1) ∈ S.Ω j) ∧
        ¬(levelPoint S j b.2 ∈ S.Ω (j + 1) ∨ levelPoint S j (b.2 + unit _ b.1) ∈ S.Ω (j + 1))) := by
  rw [RetainedInteriorStraddling.levelPoint_step S hj]
  simp only [IsLayerBond, not_or]
  exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨hj, levelPoint_mem_lattice S hj _, h.1, h.2⟩⟩

/-- **The bonds of the layers are preserved** by an isometry with a translation in `T^{(J)}`, `j ≤ J`, preserving the
domains (`ends_iso`). -/
lemma isLB_iso (S : SeqDom) {j J : ℕ} (hj : j ≤ J) (hJ : J ≤ S.k) (t : Site (SequenceAverages.N0 S))
    (ht : S.ef t ∈ S.TL J) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (b : Fin 4 × Site (nn (hS S) S.mT S.k j)) :
    IsLayerBond S (j, levelPoint S j (P.bondImg (levelTrans S j t) b).2, (P.bondImg (levelTrans S j t) b).1) ↔
      IsLayerBond S (j, levelPoint S j b.2, b.1) := by
  have e1 := P.ends_iso _ (fun x => levelPoint S j x ∈ S.Ω j)
    (fun x => P.levelPoint_iso_mem S hj hJ t ht hΩ j x) b
  have e2 := P.ends_iso _ (fun x => levelPoint S j x ∈ S.Ω (j + 1))
    (fun x => P.levelPoint_iso_mem S hj hJ t ht hΩ (j + 1) x) b
  exact (isLB_iff S (hj.trans hJ) _).trans ((and_congr e1 (not_congr e2)).trans (isLB_iff S (hj.trans hJ) b).symm)

/-- **The data of an isometry of a sequence**: the translation lies in `T^{(J)}`, the domains are preserved, and the
bonds of the layers have scales at most `J`. -/
structure IsoData (S : SeqDom) (J : ℕ) (t : Site (SequenceAverages.N0 S)) : Prop where
  le_k : J ≤ S.k
  mem : S.ef t ∈ S.TL J
  dom : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i
  lev : ∀ q, IsLayerBond S q → q.1 ≤ J
  levB : ∀ q ∈ S.detSet, q.1 ≤ J
  empty : ∀ j, J < j → S.Ω j = ∅

/-- **The image of a bond of the layers**, the positive representative of `rc`: the image `bondImg` of the bond
`(μ, crd_j y)` of the level `j`. -/
def lbImg (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (c : LBond S) : LBond S :=
  ⟨(c.1.1, levelPoint S c.1.1 (P.bondImg (levelTrans S c.1.1 t) (c.1.2.2, crd S c.1.1 c.1.2.1)).2,
      (P.bondImg (levelTrans S c.1.1 t) (c.1.2.2, crd S c.1.1 c.1.2.1)).1), by
    have hc := c.2
    have hj := hd.lev _ hc
    refine (P.isLB_iso S hj hd.le_k t hd.mem hd.dom _).2 ?_
    show IsLayerBond S (c.1.1, levelPoint S c.1.1 (crd S c.1.1 c.1.2.1), c.1.2.2)
    rw [levelPoint_crd S (hj.trans hd.le_k) hc.2.1]
    exact hc⟩

lemma lbImg_injective (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) :
    Function.Injective (P.lbImg S hd) := by
  rintro ⟨⟨j₁, y₁, μ₁⟩, hc₁⟩ ⟨⟨j₂, y₂, μ₂⟩, hc₂⟩ e
  have e1 := congrArg Subtype.val e
  simp only [lbImg, Prod.mk.injEq] at e1
  obtain ⟨rfl, e2, e3⟩ := e1
  have hjk : j₁ ≤ S.k := (hd.lev _ hc₁).trans hd.le_k
  have hb : P.bondImg (levelTrans S j₁ t) (μ₁, crd S j₁ y₁) = P.bondImg (levelTrans S j₁ t) (μ₂, crd S j₁ y₂) :=
    Prod.ext e3 (levelPoint_injective S hjk e2)
  have hb' := (P.bondEquiv (levelTrans S j₁ t)).injective hb
  simp only [Prod.mk.injEq] at hb'
  obtain ⟨rfl, hy⟩ := hb'
  have : y₁ = y₂ := by
    rw [← levelPoint_crd S hjk (show y₁ ∈ S.TL j₁ from hc₁.2.1), ← levelPoint_crd S hjk (show y₂ ∈ S.TL j₁ from hc₂.2.1),
      hy]
  subst this
  rfl

/-- The images of the bonds of the layers as an equivalence (an injection of a finite set). -/
def lbEquiv (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) : LBond S ≃ LBond S :=
  Equiv.ofBijective (P.lbImg S hd) (Finite.injective_iff_bijective.1 (P.lbImg_injective S hd))

lemma lbEquiv_apply (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (c : LBond S) :
    P.lbEquiv S hd c = P.lbImg S hd c := rfl

/-- The value of the transport at the image of `c = (j, y, μ)`: the value at `c`, negated and conjugated by
`Mʲ(W)(c)⁻¹` when `μ` is reflected. -/
def lbVal (S : SeqDom) (W : Config N (SequenceAverages.N0 S)) (ν : LBond S → Mat) (c : LBond S) : Mat :=
  if P.neg c.1.2.2 then
    -Ad ((Mpow (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) W c.1.1) c.1.2.2 (crd S c.1.1 c.1.2.1))⁻¹
      (ν c)
  else ν c

/-- **The transport of the functions on the bonds of the layers** at `W` (`lbVal` at the preimage). -/
def isoLB (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (W : Config N (SequenceAverages.N0 S)) (ν : LBond S → Mat) : LBond S → Mat := fun c' =>
  P.lbVal S W ν ((P.lbEquiv S hd).symm c')

lemma isoLB_img (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (W : Config N (SequenceAverages.N0 S)) (ν : LBond S → Mat) (c : LBond S) :
    P.isoLB S hd W ν (P.lbEquiv S hd c) = P.lbVal S W ν c := by
  simp only [isoLB, Equiv.symm_apply_apply]

/-- **The pairing of the functions on the bonds of the layers is invariant under the transport**. -/
lemma pairLB_isoLB (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (W : Config N (SequenceAverages.N0 S)) (ν η : LBond S → Mat) :
    pairLB S N (P.isoLB S hd W ν) (P.isoLB S hd W η) = pairLB S N ν η := by
  simp only [pairLB, CriticalConcrete.pairF, ConcretePairing.wpair_apply]
  refine (Fintype.sum_equiv (P.lbEquiv S hd) _ _ fun c => ?_).symm
  rw [P.isoLB_img, P.isoLB_img]
  have hac : (P.lbEquiv S hd c).ac = c.ac := rfl
  rw [hac]
  unfold lbVal
  split_ifs
  · rw [neg_mul_neg, SFCov.ntr_Ad_Ad]
  · rfl

lemma levelTrans_zero (S : SeqDom) (t : Site (SequenceAverages.N0 S)) : levelTrans S 0 t = t :=
  crd_zero_emb S t

/-- **`Q` of the sequence is transported**: `Q(rW)(A') = (Q(W)A)'`, the transport of the functions on the bonds of the
layers at `W` (`Qcomp_config` at the levels `j ≤ J`, `isoForm_at_bondImg`). -/
theorem Qseq_config (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (W : Config N (SequenceAverages.N0 S))
    (hloops : ∀ j < J, ∀ (κ' : Fin 4) (y' : Site (nn (hS S) S.mT S.k (j + 1))), P.neg (P.σ.symm κ') = true →
      ∀ x Γ Γ', ‖(((Mpow (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) j).hol
        (lpath (up (hS S) S.mT S.k j y') κ' (2 * hS S + 1) (BlockPaths.offP (hS S)) (BlockPaths.ordG (hS S)) x Γ Γ') :
          GLN) : Mat) - 1‖ ≤ 1 / 4)
    (hb : ∀ j < J, ∀ (κ : Fin 4) (z : Site (nn (hS S) S.mT S.k (j + 1))),
      P.BondIso (levelTrans S j t) (Mpow (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) W j)
        (up (hS S) S.mT S.k j z) κ (hS S))
    (A : Form1 N (SequenceAverages.N0 S)) :
    Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) (RetainedUnit.isoForm P t W A) =
      P.isoLB S hd W (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) W A) := by
  have h0 := levelTrans_zero S t
  have ht' : ∀ j < J, up (hS S) S.mT S.k j (levelTrans S (j + 1) t) = levelTrans S j t :=
    fun j hj => up_levelTrans S hj hd.le_k t hd.mem
  have hQ := P.Qcomp_config (hS S) S.mT S.k J hd.le_k (fun j => levelTrans S j t) ht' W
    (by intro j hj κ' y' hneg x Γ Γ'; simpa only [h0] using hloops j hj κ' y' hneg x Γ Γ') hb A
  simp only [h0] at hQ
  funext c'
  obtain ⟨c, rfl⟩ := (P.lbEquiv S hd).surjective c'
  rw [P.isoLB_img]
  have hj : c.1.1 ≤ J := hd.lev _ c.2
  have hjk : c.1.1 ≤ S.k := hj.trans hd.le_k
  rw [Qseq_apply]
  show Qcomp (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) c.1.1
      (RetainedUnit.isoForm P t W A) (P.bondImg (levelTrans S c.1.1 t) (c.1.2.2, crd S c.1.1 c.1.2.1)).1
      (crd S c.1.1 (levelPoint S c.1.1 (P.bondImg (levelTrans S c.1.1 t) (c.1.2.2, crd S c.1.1 c.1.2.1)).2)) = _
  rw [RetainedInteriorStraddling.levelCoordinates S hjk, hQ c.1.1 hj, P.isoForm_at_bondImg]
  rfl

/-- **The conditions of the transport of the averages of a sequence**: the cone conditions `ConeQ` at the images of
the bonds of the layers and `ConeQp` at the images of the points of `𝐁` (only near the layers), with the room
`4h + 2 ≤ ℓ_𝕋/a_l` of the boxes. -/
structure SeqIso (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (W : Config N (SequenceAverages.N0 S)) : Prop where
  dims : ∀ l, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k l
  cone : ∀ c : LBond S, P.ConeQ (hS S) S.mT S.k W (fun j => levelTrans S j t) c.1.1
    (P.bondImg (levelTrans S c.1.1 t) (c.1.2.2, crd S c.1.1 c.1.2.1)).1
    (P.bondImg (levelTrans S c.1.1 t) (c.1.2.2, crd S c.1.1 c.1.2.1)).2
  coneP : ∀ y : BPt S, P.ConeQp (hS S) S.mT S.k W (fun j => levelTrans S j t) y.1.1
    (P.apply (crd S y.1.1 y.1.2) + levelTrans S y.1.1 t)

/-- **`Q` of the sequence is transported** under the cone conditions at the bonds of the layers
(`Qcomp_config_at`, `isoForm_at_bondImg`). -/
theorem Qseq_config_cone (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (W : Config N (SequenceAverages.N0 S)) (hs : P.SeqIso S hd W) (A : Form1 N (SequenceAverages.N0 S)) :
    Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) (RetainedUnit.isoForm P t W A) =
      P.isoLB S hd W (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) W A) := by
  have h0 := levelTrans_zero S t
  have ht' : ∀ j < J, up (hS S) S.mT S.k j (levelTrans S (j + 1) t) = levelTrans S j t :=
    fun j hj => up_levelTrans S hj hd.le_k t hd.mem
  funext c'
  obtain ⟨c, rfl⟩ := (P.lbEquiv S hd).surjective c'
  rw [P.isoLB_img]
  have hj : c.1.1 ≤ J := hd.lev _ c.2
  have hjk : c.1.1 ≤ S.k := hj.trans hd.le_k
  rw [Qseq_apply]
  show Qcomp (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) c.1.1
      (RetainedUnit.isoForm P t W A) (P.bondImg (levelTrans S c.1.1 t) (c.1.2.2, crd S c.1.1 c.1.2.1)).1
      (crd S c.1.1 (levelPoint S c.1.1 (P.bondImg (levelTrans S c.1.1 t) (c.1.2.2, crd S c.1.1 c.1.2.1)).2)) = _
  rw [RetainedInteriorStraddling.levelCoordinates S hjk]
  have hQ := P.Qcomp_config_at (hS S) S.mT S.k hs.dims J hd.le_k (fun j => levelTrans S j t) ht' W A c.1.1 hj _ _
    (hs.cone c)
  simp only [h0] at hQ
  rw [hQ, P.isoForm_at_bondImg]
  rfl

/-- **`Q^*` is transported**: `Q^*(rW)(ν') = (Q^*(W)ν)'` (the transpose: `Qseq_config` and the invariance of both
pairings). -/
theorem QseqStar_config (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (W : Config N (SequenceAverages.N0 S)) (hs : P.SeqIso S hd W) (ν : LBond S → Mat) :
    QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) (P.isoLB S hd W ν) =
      RetainedUnit.isoForm P t W (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) W ν) := by
  rw [← sub_eq_zero]
  refine (ConcretePairing.pairForm1_nondegenerate (a0_pos S)).1 _ fun B' => ?_
  obtain ⟨B, rfl⟩ : ∃ B, B' = RetainedUnit.isoForm P t W B :=
    ⟨(P.isoFormCLE t W).symm B', by rw [← isoFormCLE_apply, ContinuousLinearEquiv.apply_symm_apply]⟩
  rw [LinearMap.map_sub₂, QseqStar_spec, P.Qseq_config_cone S hd W hs, P.pairLB_isoLB,
    P.pairForm1_isoForm, QseqStar_spec, sub_self]

/-- A weight depending on the scale only commutes with the transport. -/
lemma isoLB_mulW (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (W : Config N (SequenceAverages.N0 S)) (w : LBond S → ℂ) (hw : ∀ c, w (P.lbEquiv S hd c) = w c)
    (ν : LBond S → Mat) :
    ConcretePairing.mulW w (P.isoLB S hd W ν) = P.isoLB S hd W (ConcretePairing.mulW w ν) := by
  funext c'
  obtain ⟨c, rfl⟩ := (P.lbEquiv S hd).surjective c'
  simp only [ConcretePairing.mulW, LinearMap.coe_mk, AddHom.coe_mk]
  rw [P.isoLB_img, P.isoLB_img, hw]
  unfold lbVal
  split_ifs
  · simp only [Ad_smul, smul_neg]
  · rfl

/-- **`Q^*𝖺Q` is transported**. -/
theorem constraintOp_config (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (W : Config N (SequenceAverages.N0 S)) (hs : P.SeqIso S hd W) (aa : ℂ) (A : Form1 N (SequenceAverages.N0 S)) :
    constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) aa (RetainedUnit.isoForm P t W A) =
      RetainedUnit.isoForm P t W (constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) W aa A) := by
  simp only [constraintOp, LinearMap.comp_apply]
  rw [P.Qseq_config_cone S hd W hs, P.isoLB_mulW S hd W _ (fun c => rfl), P.QseqStar_config S hd W hs]

/-! ### L2: the `0`-forms, `D`, `D^*`, and the averages of the `0`-forms -/

/-- **The transport of the `0`-forms**: `(rλ)(x) = λ(r⁻¹x)`. -/
def iso0 {n : ℕ} [NeZero n] (t : Site n) (l : Form0 N n) : Form0 N n := fun x => l (P.inv (x - t))

lemma iso0_apply_iso {n : ℕ} [NeZero n] (t : Site n) (l : Form0 N n) (z : Site n) :
    P.iso0 t l (P.apply z + t) = l z := by
  simp only [iso0, add_sub_cancel_right, inv_apply']

/-- The pairing of the `0`-forms is invariant under the transport. -/
lemma pairForm0_iso0 {n : ℕ} [NeZero n] (t : Site n) (a : ℂ) (l l' : Form0 N n) :
    SequenceOperators.pairForm0 a (P.iso0 t l) (P.iso0 t l') = SequenceOperators.pairForm0 a l l' := by
  simp only [SequenceOperators.pairForm0, ConcretePairing.wpair_apply]
  refine (Fintype.sum_equiv (P.siteEquiv t) _ _ fun x => ?_).symm
  simp only [siteEquiv, Equiv.coe_fn_mk, iso0_apply_iso]

/-- **`D` is transported**: `D_{rW}(rλ) = (D_Wλ)'` (at the image of a bond in a reflected direction both ends are
exchanged and the value of `rW` is `W(b)⁻¹`). -/
theorem D0_config {n : ℕ} [NeZero n] (a : ℂ) (t : Site n) (W : Config N n) (l : Form0 N n) :
    D0 a (P.config t W) (P.iso0 t l) = RetainedUnit.isoForm P t W (D0 a W l) := by
  funext ν y
  obtain ⟨b, hb⟩ := (P.bondEquiv t).surjective (ν, y)
  have h1 : ν = (P.bondImg t b).1 := by rw [show P.bondImg t b = P.bondEquiv t b from rfl, hb]
  have h2 : y = (P.bondImg t b).2 := by rw [show P.bondImg t b = P.bondEquiv t b from rfl, hb]
  subst h1 h2
  rw [P.isoForm_at_bondImg]
  obtain ⟨μ, z⟩ := b
  by_cases hf : P.neg μ = true
  · have e1 : P.apply z + t - unit n (P.σ μ) + unit n (P.σ μ) - t = P.apply z := by abel
    have e2 : P.apply z + t - unit n (P.σ μ) - t = P.apply z - unit n (P.σ μ) := by abel
    have e3 : P.inv (P.apply z - unit n (P.σ μ)) = z + unit n μ := by
      rw [inv_sub, inv_apply', P.inv_unit, Equiv.symm_apply_apply, if_pos hf, sub_neg_eq_add]
    simp only [bondImg, hf, ↓reduceIte, D0, Dfw, config, iso0, Equiv.symm_apply_apply,
      show P.apply z + t - unit n (P.σ μ) + unit n (P.σ μ) = P.apply z + t by abel, add_sub_cancel_right,
      inv_apply', e2, e3]
    rw [Ad_smul, Ad_sub, Ad_inv_Ad, smul_sub, smul_sub, neg_sub]
  · have hf' : P.neg μ = false := by simpa using hf
    have e3 : P.inv (P.apply z + unit n (P.σ μ)) = z + unit n μ := by
      rw [inv_add, inv_apply', P.inv_unit, Equiv.symm_apply_apply, hf']
      rfl
    simp only [bondImg, hf, Bool.false_eq_true, ↓reduceIte, D0, Dfw, config, iso0, Equiv.symm_apply_apply,
      add_sub_cancel_right, inv_apply', show P.apply z + t + unit n (P.σ μ) - t = P.apply z + unit n (P.σ μ) by abel,
      e3]

/-- **`D^*` is transported**: `D^*_{rW}(A') = r(D^*_WA)` (the transpose of `D`, both pairings invariant). -/
theorem Ds1_config {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r) (t : Site n) (W : Config N n) (A : Form1 N n) :
    SequenceOperators.Ds1L (r : ℂ) (P.config t W) (RetainedUnit.isoForm P t W A) =
      P.iso0 t (SequenceOperators.Ds1L (r : ℂ) W A) := by
  rw [← sub_eq_zero]
  refine (SequenceOperators.pairForm0_nondegenerate (N := N) (n := n) hr).1 _ fun l' => ?_
  obtain ⟨l, rfl⟩ : ∃ l, l' = P.iso0 t l := ⟨fun x => l' (P.apply x + t), by
    funext x; simp only [iso0, apply_inv', sub_add_cancel]⟩
  rw [LinearMap.map_sub₂, ConcretePairing.wpair_symm, ← SequenceOperators.D0L_transpose,
    SequenceOperators.D0L_apply, P.D0_config, P.pairForm1_isoForm, ← SequenceOperators.D0L_apply,
    SequenceOperators.D0L_transpose, ConcretePairing.wpair_symm _ l (SequenceOperators.Ds1L (r : ℂ) W A),
    ← P.pairForm0_iso0 t (r : ℂ) (SequenceOperators.Ds1L (r : ℂ) W A) l, sub_self]

end SignedPerm

/-! ### L2: the averages of the `0`-forms of a level and the composite `Q'_j` -/

namespace SignedPerm

open AverageHolo LatticePaths MultiscaleAverages RelativeAverage

variable {N : ℕ} (P : SignedPerm) (h m k : ℕ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `L(Pz + t') = P(Lz) + Lt'`. -/
lemma up_iso' (j : ℕ) (hj : j < k) (t' z : Site (nn h m k (j + 1))) :
    up h m k j (P.apply z + t') = P.apply (up h m k j z) + up h m k j t' := by
  rw [LevelsBridge.up_add h m k j hj, P.up_applyP h m k j hj]

/-- **The block average of the `0`-forms is transported**: `Q'(rV)(rλ) = r'(Q'(V)λ)`, when the transports from the
centres `Lz` at `V` and from their images at `rV` are good (`trans_config`, the points of the blocks permuted). -/
theorem QpStep_config (j : ℕ) (hj : j < k) (t' : Site (nn h m k (j + 1))) (V : Config N (nn h m k j))
    (hg : ∀ z : Site (nn h m k (j + 1)), GoodAt V (up h m k j z) h ∧
      GoodAt (P.config (up h m k j t') V) (P.apply (up h m k j z) + up h m k j t') h)
    (lam : Form0 N (nn h m k j)) :
    SequenceOperators.QpStep h m k j (P.config (up h m k j t') V) (P.iso0 (up h m k j t') lam) =
      P.iso0 t' (SequenceOperators.QpStep h m k j V lam) := by
  funext y'
  obtain ⟨z, rfl⟩ : ∃ z, y' = P.apply z + t' := ⟨P.inv (y' - t'), by rw [apply_inv', sub_add_cancel]⟩
  rw [P.iso0_apply_iso, SequenceOperators.QpStep_apply, SequenceOperators.QpStep_apply, P.up_iso' h m k j hj]
  unfold blockAvg
  have hs : ∑ x : BlockPaths.Pts h, Ad (trans (P.config (up h m k j t') V) (P.apply (up h m k j z) + up h m k j t') h x)
      (P.iso0 (up h m k j t') lam (ofs (P.apply (up h m k j z) + up h m k j t') (BlockPaths.offP h x))) =
      ∑ x : BlockPaths.Pts h, Ad (trans V (up h m k j z) h x) (lam (ofs (up h m k j z) (BlockPaths.offP h x))) := by
    refine (Fintype.sum_equiv (P.ptsEquiv h) _ _ fun x => ?_).symm
    simp only [ptsEquiv, Equiv.coe_fn_mk]
    rw [P.trans_config _ _ V h x (hg z).1 (hg z).2, offP_ptsP, ofs_add_right, ← P.apply_ofs, P.iso0_apply_iso]
  rw [hs]

/-- **The composite `Q'_j` is transported**: `Q'_j(r₀U)(r₀λ) = r_j(Q'_j(U)λ)` for `j ≤ J`. -/
theorem Qpcomp_config (J : ℕ) (hJ : J ≤ k) (t : ∀ j, Site (nn h m k j))
    (ht : ∀ j < J, up h m k j (t (j + 1)) = t j) (U : Config N (nn h m k 0))
    (hloops : ∀ j < J, ∀ (κ' : Fin 4) (y' : Site (nn h m k (j + 1))), P.neg (P.σ.symm κ') = true →
      ∀ x Γ Γ', ‖(((Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j).hol
        (lpath (up h m k j y') κ' (2 * h + 1) (BlockPaths.offP h) (BlockPaths.ordG h) x Γ Γ') : GLN) : Mat) - 1‖ ≤
          1 / 4)
    (hb : ∀ j < J, ∀ (κ : Fin 4) (z : Site (nn h m k (j + 1))),
      P.BondIso (t j) (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j) (up h m k j z) κ h)
    (lam : Form0 N (nn h m k 0)) :
    ∀ j ≤ J, SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j
        (P.iso0 (t 0) lam) =
      P.iso0 (t j) (SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j lam)
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := Qpcomp_config J hJ t ht U hloops hb lam j (by omega)
    rw [SequenceOperators.Qpcomp_succ, SequenceOperators.Qpcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply, ih,
      P.Mpow_config h m k J hJ t ht U hloops j (by omega)]
    have hbj := hb j (by omega)
    rw [← ht j (by omega)] at hbj ⊢
    exact P.QpStep_config h m k j (by omega) (t (j + 1)) _ (fun z => ⟨(hbj 0 z).good0, (hbj 0 z).good0'⟩) _

/-- **The block average of the `0`-forms at one site is transported** (`QpStep_config` at a single site). -/
theorem QpStep_config_at (j : ℕ) (hj : j < k) (t' : Site (nn h m k (j + 1))) (V : Config N (nn h m k j))
    (y' : Site (nn h m k (j + 1)))
    (hg : GoodAt V (up h m k j (P.inv (y' - t'))) h ∧
      GoodAt (P.config (up h m k j t') V) (P.apply (up h m k j (P.inv (y' - t'))) + up h m k j t') h)
    (lam : Form0 N (nn h m k j)) :
    SequenceOperators.QpStep h m k j (P.config (up h m k j t') V) (P.iso0 (up h m k j t') lam) y' =
      P.iso0 t' (SequenceOperators.QpStep h m k j V lam) y' := by
  set z := P.inv (y' - t') with hzdef
  have hy : y' = P.apply z + t' := by rw [hzdef, apply_inv', sub_add_cancel]
  rw [hy, P.iso0_apply_iso, SequenceOperators.QpStep_apply, SequenceOperators.QpStep_apply, P.up_iso' h m k j hj]
  unfold blockAvg
  have hs : ∑ x : BlockPaths.Pts h, Ad (trans (P.config (up h m k j t') V) (P.apply (up h m k j z) + up h m k j t') h x)
      (P.iso0 (up h m k j t') lam (ofs (P.apply (up h m k j z) + up h m k j t') (BlockPaths.offP h x))) =
      ∑ x : BlockPaths.Pts h, Ad (trans V (up h m k j z) h x) (lam (ofs (up h m k j z) (BlockPaths.offP h x))) := by
    refine (Fintype.sum_equiv (P.ptsEquiv h) _ _ fun x => ?_).symm
    simp only [ptsEquiv, Equiv.coe_fn_mk]
    rw [P.trans_config _ _ V h x hg.1 hg.2, offP_ptsP, ofs_add_right, ← P.apply_ofs, P.iso0_apply_iso]
  rw [hs]

/-- **`Q'_j` is transported on the cones** (`trans_local` with `Mpow_config_at`, `QpStep_config_at`, by induction). -/
theorem Qpcomp_config_at (hn : ∀ l, 4 * h + 2 ≤ nn h m k l) (J : ℕ) (hJ : J ≤ k) (t : ∀ j, Site (nn h m k j))
    (ht : ∀ j < J, up h m k j (t (j + 1)) = t j) (U : Config N (nn h m k 0)) (lam : Form0 N (nn h m k 0)) :
    ∀ j ≤ J, ∀ y', P.ConeQp h m k U t j y' →
      SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j
          (P.iso0 (t 0) lam) y' =
        P.iso0 (t j) (SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j lam) y' := by
  intro j
  induction j with
  | zero => intro _ y' _; rfl
  | succ j ih =>
    intro hj y' hc
    obtain ⟨hg, hM, hQ⟩ := hc
    set V := Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j with hV
    set Y := SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j lam with hY
    show blockAvg (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j)
        (SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j
          (P.iso0 (t 0) lam)) (up h m k j y') h = _
    have hsum : ∑ x : BlockPaths.Pts h, Ad (trans (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat))
        (P.config (t 0) U) j) (up h m k j y') h x)
          (SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j
            (P.iso0 (t 0) lam) (ofs (up h m k j y') (BlockPaths.offP h x))) =
        ∑ x : BlockPaths.Pts h, Ad (trans (P.config (t j) V) (up h m k j y') h x)
          (P.iso0 (t j) Y (ofs (up h m k j y') (BlockPaths.offP h x))) :=
      Finset.sum_congr rfl fun x _ => by
        rw [RelativeAverage.trans_local (hn j) (fun ν z h1 h2 => P.Mpow_config_at h m k hn J hJ t ht U j (by omega)
          ν z (hM ν z h1 h2)) x, ih (by omega) _ (hQ x)]
    unfold blockAvg
    rw [hsum]
    rw [← ht j (by omega)] at hg ⊢
    exact P.QpStep_config_at h m k j (by omega) (t (j + 1)) V y' hg Y

end SignedPerm

/-! ### L2: the determining set; `Q'` of a sequence, `Q'^*`, `Q'^*𝖺Q'`, `Δ'_𝖺` -/

namespace SignedPerm

open AverageHolo LatticePaths MultiscaleAverages RelativeAverage Lattices SequenceAverages RetainedGauge
  SequenceIndex

variable {N : ℕ} (P : SignedPerm)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The image of a point of the determining set**: `(j, r y)` (`levelPoint_iso_Γ`). -/
def bpImg (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (y : BPt S) : BPt S :=
  ⟨(y.1.1, levelPoint S y.1.1 (P.apply (crd S y.1.1 y.1.2) + levelTrans S y.1.1 t)), by
    have hy := y.2
    have hj : y.1.1 ≤ J := hd.levB _ hy
    refine ⟨hy.1, ?_⟩
    refine (P.levelPoint_iso_Γ S hj hd.le_k t hd.mem hd.dom _).2 ?_
    rw [levelPoint_crd S (hj.trans hd.le_k) (show y.1.2 ∈ S.TL y.1.1 from hy.2.1.2)]
    exact hy.2⟩

lemma bpImg_injective (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) :
    Function.Injective (P.bpImg S hd) := by
  rintro ⟨⟨j₁, y₁⟩, hy₁⟩ ⟨⟨j₂, y₂⟩, hy₂⟩ e
  have e1 := congrArg Subtype.val e
  simp only [bpImg, Prod.mk.injEq] at e1
  obtain ⟨rfl, e2⟩ := e1
  have hjk : j₁ ≤ S.k := hy₁.1
  have e3 := levelPoint_injective S hjk e2
  have e4 : crd S j₁ y₁ = crd S j₁ y₂ := (P.siteEquiv (levelTrans S j₁ t)).injective e3
  have : y₁ = y₂ := by
    rw [← levelPoint_crd S hjk (show y₁ ∈ S.TL j₁ from hy₁.2.1.2),
      ← levelPoint_crd S hjk (show y₂ ∈ S.TL j₁ from hy₂.2.1.2), e4]
  subst this
  rfl

/-- The images of the points of the determining set as an equivalence. -/
def bpEquiv (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) : BPt S ≃ BPt S :=
  Equiv.ofBijective (P.bpImg S hd) (Finite.injective_iff_bijective.1 (P.bpImg_injective S hd))

/-- **The transport of the functions on the determining set**: `(rμ)(ry) = μ(y)`. -/
def isoB (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (μ : BPt S → Mat) :
    BPt S → Mat := fun y' => μ ((P.bpEquiv S hd).symm y')

lemma isoB_img (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (μ : BPt S → Mat)
    (y : BPt S) : P.isoB S hd μ (P.bpEquiv S hd y) = μ y := by
  simp only [isoB, Equiv.symm_apply_apply]

lemma pairB_isoB (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (μ μ' : BPt S → Mat) : pairB S N (P.isoB S hd μ) (P.isoB S hd μ') = pairB S N μ μ' := by
  simp only [pairB, CriticalConcrete.pairF, ConcretePairing.wpair_apply]
  refine (Fintype.sum_equiv (P.bpEquiv S hd) _ _ fun y => ?_).symm
  rw [P.isoB_img, P.isoB_img]
  rfl

lemma isoB_mulW (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (w : BPt S → ℂ) (hw : ∀ y, w (P.bpEquiv S hd y) = w y) (μ : BPt S → Mat) :
    ConcretePairing.mulW w (P.isoB S hd μ) = P.isoB S hd (ConcretePairing.mulW w μ) := by
  funext y'
  obtain ⟨y, rfl⟩ := (P.bpEquiv S hd).surjective y'
  simp only [ConcretePairing.mulW, LinearMap.coe_mk, AddHom.coe_mk]
  rw [P.isoB_img, P.isoB_img, hw]

/-- **`Q'` of the sequence is transported**: `Q'(rW)(rλ) = r(Q'(W)λ)` (`Qpcomp_config`). -/
theorem Qpseq_config (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (W : Config N (SequenceAverages.N0 S)) (hs : P.SeqIso S hd W) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) (P.iso0 t lam) =
      P.isoB S hd (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) W lam) := by
  have h0 := levelTrans_zero S t
  have ht' : ∀ j < J, up (hS S) S.mT S.k j (levelTrans S (j + 1) t) = levelTrans S j t :=
    fun j hj => up_levelTrans S hj hd.le_k t hd.mem
  funext y'
  obtain ⟨y, rfl⟩ := (P.bpEquiv S hd).surjective y'
  rw [P.isoB_img]
  have hj : y.1.1 ≤ J := hd.levB _ y.2
  have hjk : y.1.1 ≤ S.k := hj.trans hd.le_k
  have hQ := P.Qpcomp_config_at (hS S) S.mT S.k hs.dims J hd.le_k (fun j => levelTrans S j t) ht' W lam y.1.1 hj _
    (hs.coneP y)
  simp only [h0] at hQ
  rw [SequenceOperators.Qpseq_apply]
  show SequenceOperators.Qpcomp (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) y.1.1
      (P.iso0 t lam) (crd S y.1.1 (levelPoint S y.1.1 (P.apply (crd S y.1.1 y.1.2) + levelTrans S y.1.1 t))) = _
  rw [RetainedInteriorStraddling.levelCoordinates S hjk, hQ, P.iso0_apply_iso]
  rfl

/-- **`Q'^*` is transported** (the transpose). -/
theorem QpseqStar_config (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (W : Config N (SequenceAverages.N0 S)) (hs : P.SeqIso S hd W) (μ : BPt S → Mat) :
    SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) (P.isoB S hd μ) =
      P.iso0 t (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) W μ) := by
  rw [← sub_eq_zero]
  refine (SequenceOperators.pairForm0_nondegenerate (N := N) (a0_pos S)).1 _ fun l' => ?_
  obtain ⟨l, rfl⟩ : ∃ l, l' = P.iso0 t l := ⟨fun x => l' (P.apply x + t), by
    funext x; simp only [iso0, apply_inv', sub_add_cancel]⟩
  rw [LinearMap.map_sub₂, SequenceOperators.QpseqStar_spec, P.Qpseq_config S hd W hs, P.pairB_isoB,
    P.pairForm0_iso0, SequenceOperators.QpseqStar_spec, sub_self]

/-- **`Q'^*𝖺Q'` is transported**. -/
theorem constraintOp0_config (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (W : Config N (SequenceAverages.N0 S)) (hs : P.SeqIso S hd W) (aa : ℝ) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) aa (P.iso0 t lam) =
      P.iso0 t (SequenceOperators.constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) W aa lam) := by
  simp only [SequenceOperators.constraintOp0, LinearMap.comp_apply]
  rw [P.Qpseq_config S hd W hs, P.isoB_mulW S hd _ (fun y => rfl), P.QpseqStar_config S hd W hs]

/-- **`Δ'_𝖺 = D^*D + Q'^*𝖺Q'` is transported**. -/
theorem DeltaP_config (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (W : Config N (SequenceAverages.N0 S)) (hs : P.SeqIso S hd W) (aa : ℝ) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) aa (P.iso0 t lam) =
      P.iso0 t (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) W aa lam) := by
  simp only [SequenceOperators.DeltaP, LinearMap.add_apply, LinearMap.comp_apply]
  rw [SequenceOperators.D0L_apply, P.D0_config, P.Ds1_config (a0_pos S), P.constraintOp0_config S hd W hs]
  rfl

/-! ### L3: the blocks and the compressions -/

lemma isMul_add {n m : ℕ} {u v : ZMod n} (hu : Blocks.IsMul m u) (hv : Blocks.IsMul m v) : Blocks.IsMul m (u + v) := by
  obtain ⟨r, rfl⟩ := hu
  obtain ⟨s, rfl⟩ := hv
  exact ⟨r + s, by push_cast; ring⟩

lemma isMul_neg {n m : ℕ} {u : ZMod n} (hu : Blocks.IsMul m u) : Blocks.IsMul m (-u) := by
  obtain ⟨r, rfl⟩ := hu
  exact ⟨-r, by push_cast; ring⟩

/-- The nearest point of `T^{(j)}` commutes with the reflection. -/
lemma cen1_neg {n L j : ℕ} [NeZero n] (hL : Odd L) (hj : L ^ j ∣ n) (v : ZMod n) :
    Blocks.cen1 L j (-v) = -Blocks.cen1 L j v :=
  (Blocks.eq_cen1 hL hj (isMul_neg (Blocks.cen1_isMul j v)) (by
    rw [show -v - -Blocks.cen1 L j v = -(v - Blocks.cen1 L j v) by ring, Blocks.cd_neg]
    exact Blocks.cd_sub_cen1_le hL j v)).symm

/-- The nearest point of `T^{(j)}` commutes with the translations by the points of `T^{(j)}`. -/
lemma cen1_add {n L j : ℕ} [NeZero n] (hL : Odd L) (hj : L ^ j ∣ n) (v s : ZMod n) (hs : Blocks.IsMul (L ^ j) s) :
    Blocks.cen1 L j (v + s) = Blocks.cen1 L j v + s :=
  (Blocks.eq_cen1 hL hj (isMul_add (Blocks.cen1_isMul j v) hs) (by
    rw [show v + s - (Blocks.cen1 L j v + s) = v - Blocks.cen1 L j v by ring]
    exact Blocks.cd_sub_cen1_le hL j v)).symm

/-- **The centres of the blocks are transported**: `cen_j(Px + t) = P cen_j(x) + t` for `t ∈ T^{(j)}`. -/
lemma cen_iso {n L j : ℕ} [NeZero n] (hL : Odd L) (hj : L ^ j ∣ n) (x t : Site n) (ht : Blocks.InLat L j t) :
    Blocks.cen L j (P.apply x + t) = P.apply (Blocks.cen L j x) + t := by
  funext ν
  simp only [Blocks.cen, Pi.add_apply, apply, sgn]
  rw [cen1_add hL hj _ _ (ht ν)]
  split_ifs
  · rw [neg_one_mul, neg_one_mul, cen1_neg hL hj]
  · rw [one_mul, one_mul]

/-- `ef(Px + t) = P·ef(x) + ef(t)`. -/
lemma ef_iso (S : SeqDom) (x t : Site (SequenceAverages.N0 S)) :
    S.ef (P.apply x + t) = P.applyT (S.ef x) + S.ef t :=
  P.levelPoint_config S 0 x t

/-- The fine isometry `x ↦ Px + t` preserves the domains of the fine sequence. -/
lemma toDomSeq_iso (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (j : ℕ)
    (x : Site (SequenceAverages.N0 S)) : P.apply x + t ∈ S.toDomSeq.Ω j ↔ x ∈ S.toDomSeq.Ω j := by
  show S.ef (P.apply x + t) ∈ S.Ω j ↔ S.ef x ∈ S.Ω j
  rw [P.ef_iso]
  exact (hd.dom j _).symm

/-- **The scale of a point is preserved**. -/
lemma sc_iso (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (x : Site (SequenceAverages.N0 S)) : S.toDomSeq.sc (P.apply x + t) = S.toDomSeq.sc x := by
  classical
  apply le_antisymm
  · exact Nat.le_findGreatest (Nat.findGreatest_le _) ((P.toDomSeq_iso S hd _ x).1 (S.toDomSeq.mem_sc _))
  · exact Nat.le_findGreatest (Nat.findGreatest_le _) ((P.toDomSeq_iso S hd _ x).2 (S.toDomSeq.mem_sc x))

/-- The scales of the points are at most `J`. -/
lemma sc_le_J (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (x : Site (SequenceAverages.N0 S)) : S.toDomSeq.sc x ≤ J := by
  by_contra h
  push_neg at h
  have hm : S.ef x ∈ S.Ω (S.toDomSeq.sc x) := S.toDomSeq.mem_sc x
  rw [hd.empty _ h] at hm
  exact hm

/-- The translation lies in `T^{(j)}` for `j ≤ J`, on the fine sites. -/
lemma inLat_t (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) {j : ℕ} (hj : j ≤ J) :
    Blocks.InLat S.L j t := by
  have h := (inLat_iff S.Lpos (N0_eq S) t).2 hd.mem
  intro ν
  obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hj
  have e : S.L ^ J = S.L ^ j * S.L ^ d := by rw [hd', pow_add]
  have hν := h ν
  rw [e] at hν
  exact hν.of_mul

lemma pow_dvd_N0 (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) : S.L ^ j ∣ SequenceAverages.N0 S := by
  rw [N0_eq]
  exact (pow_dvd_pow S.L (by omega : j ≤ S.mT + S.k)).trans (dvd_mul_left _ _)

/-- **The centres of the blocks of the fine sequence are transported**. -/
lemma bc_iso (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (x : Site (SequenceAverages.N0 S)) :
    SmallFieldBlocks.bc S.toDomSeq (P.apply x + t) = P.apply (SmallFieldBlocks.bc S.toDomSeq x) + t := by
  unfold SmallFieldBlocks.bc
  rw [P.sc_iso S hd]
  exact P.cen_iso S.L_odd (pow_dvd_N0 S ((P.sc_le_J S hd x).trans hd.le_k)) x t (P.inLat_t S hd (P.sc_le_J S hd x))

/-- The determining set of the fine sequence is preserved. -/
lemma detB_iso (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (y : Site (SequenceAverages.N0 S)) :
    P.apply y + t ∈ SmallFieldBlocks.detB S.toDomSeq ↔ y ∈ SmallFieldBlocks.detB S.toDomSeq := by
  simp only [SmallFieldBlocks.detB, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x', hx'⟩
    refine ⟨P.inv (x' - t), ?_⟩
    have e := P.bc_iso S hd (P.inv (x' - t))
    rw [apply_inv', sub_add_cancel, hx'] at e
    exact ((P.siteEquiv t).injective e).symm
  · rintro ⟨x, rfl⟩
    exact ⟨P.apply x + t, P.bc_iso S hd x⟩

/-- **The blocks are transported**: `x ∈ B(ry) ↔ r⁻¹x ∈ B(y)` at the scale `j(y)`. -/
lemma Blk_iso (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    {j : ℕ} (hj : j ≤ J) (y x : Site (SequenceAverages.N0 S)) :
    P.apply x + t ∈ SmallFieldBlocks.Blk S.toDomSeq j (P.apply y + t) ↔ x ∈ SmallFieldBlocks.Blk S.toDomSeq j y := by
  simp only [SmallFieldBlocks.Blk, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [P.cen_iso (L := S.toDomSeq.L) S.L_odd (pow_dvd_N0 S (hj.trans hd.le_k)) x t (P.inLat_t S hd hj)]
  exact (P.siteEquiv t).injective.eq_iff

/-- **`𝐁_D` is preserved** when `Ω_D` is. -/
lemma BD_iso (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (D : Set (Site (SequenceAverages.N0 S))) (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D)
    (y : Site (SequenceAverages.N0 S)) :
    P.apply y + t ∈ SFBounds.BD S D ↔ y ∈ SFBounds.BD S D := by
  rw [SFBounds.mem_BD, SFBounds.mem_BD, P.detB_iso S hd, P.sc_iso S hd]
  refine and_congr_right fun _ => ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · exact (hD x).2 (h _ ((P.Blk_iso S hd (P.sc_le_J S hd y) y x).2 hx))
  · obtain ⟨x', rfl⟩ : ∃ x', x = P.apply x' + t := ⟨P.inv (x - t), by rw [apply_inv', sub_add_cancel]⟩
    exact (hD x').1 (h x' ((P.Blk_iso S hd (P.sc_le_J S hd y) y x').1 hx))

/-- The fine point of the image of a point of the determining set. -/
lemma ptOfBP_iso (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (y : BPt S) :
    SFBounds.ptOfBP S (P.bpEquiv S hd y) = P.apply (SFBounds.ptOfBP S y) + t := by
  have hj : y.1.1 ≤ J := hd.levB _ y.2
  have hjk : y.1.1 ≤ S.k := hj.trans hd.le_k
  have hy : y.1.2 ∈ S.TL y.1.1 := y.2.2.1.2
  have hy0 : y.1.2 ∈ S.TL 0 := TL_anti S (Nat.zero_le _) hy
  show crd S 0 (levelPoint S y.1.1 (P.apply (crd S y.1.1 y.1.2) + levelTrans S y.1.1 t)) =
    P.apply (crd S 0 y.1.2) + t
  rw [P.levelPoint_iso S hj hd.le_k t hd.mem, levelPoint_crd S hjk hy]
  conv_lhs => rw [← levelPoint_crd S (Nat.zero_le _) hy0]
  rw [show levelPoint S 0 (crd S 0 y.1.2) = S.ef (crd S 0 y.1.2) from rfl, ← P.ef_iso]
  exact crd_zero_emb S _

/-- **The compression onto the functions on `𝐁_D` commutes with the transport**. -/
lemma piB_isoB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {J : ℕ}
    {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (D : Set (Site (SequenceAverages.N0 S)))
    (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D) (μ : BPt S → Mat) :
    SFBounds.piB S hG D (P.isoB S hd μ) = P.isoB S hd (SFBounds.piB S hG D μ) := by
  funext y'
  obtain ⟨y, rfl⟩ := (P.bpEquiv S hd).surjective y'
  rw [P.isoB_img]
  simp only [SFBounds.piB, LinearMap.coe_mk, AddHom.coe_mk, P.ptOfBP_iso S hd, P.BD_iso S hd D hD, P.isoB_img]

/-- The compression of the `0`-forms commutes with the transport when `Ω_D` is preserved. -/
lemma piF0_iso0 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] (t : Site n) (D : Set (Site n))
    (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D) (l : Form0 N n) :
    SequenceOperators.piF0 hG D (P.iso0 t l) = P.iso0 t (SequenceOperators.piF0 hG D l) := by
  funext x
  obtain ⟨z, rfl⟩ : ∃ z, x = P.apply z + t := ⟨P.inv (x - t), by rw [apply_inv', sub_add_cancel]⟩
  simp only [SequenceOperators.piF0, LinearMap.coe_mk, AddHom.coe_mk, P.iso0_apply_iso]
  by_cases hz : z ∈ D
  · rw [Set.indicator_of_mem ((hD z).1 hz), Set.indicator_of_mem hz, P.iso0_apply_iso]
  · rw [Set.indicator_of_notMem (fun h => hz ((hD z).2 h)), Set.indicator_of_notMem hz]

lemma proj_neg' [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Mat) : piProj hG (-X) = -piProj hG X := by
  rw [← neg_one_smul ℂ X, proj_smul, neg_one_smul]

/-- The bonds of `Ω_D` (both ends in `Ω_D`) are preserved. -/
lemma bondsOf_iso {n : ℕ} [NeZero n] (t : Site n) (D : Set (Site n)) (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D)
    (b : Fin 4 × Site n) :
    (P.bondImg t b).2 ∈ SequenceOperators.bondsOf D (P.bondImg t b).1 ↔ b.2 ∈ SequenceOperators.bondsOf D b.1 := by
  simp only [SequenceOperators.bondsOf, Set.mem_setOf_eq]
  rcases P.bondImg_ends t b with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, h1, ← hD, ← hD]
  · rw [h2, h1, ← hD, ← hD, and_comm]

/-- **The compression of the `1`-forms commutes with the transport** when `Ω_D` is preserved and the values of `W`
lie in `G^c`. -/
lemma piF1_isoForm [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] (t : Site n) (W : Config N n)
    (hW : ∀ μ x, (W μ x)⁻¹ ∈ G.complexified) (D : Set (Site n)) (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D)
    (A : Form1 N n) :
    SequenceOperators.piF1 hG D (RetainedUnit.isoForm P t W A) =
      RetainedUnit.isoForm P t W (SequenceOperators.piF1 hG D A) := by
  funext ν y
  obtain ⟨b, hb⟩ := (P.bondEquiv t).surjective (ν, y)
  have h1 : ν = (P.bondImg t b).1 := by rw [show P.bondImg t b = P.bondEquiv t b from rfl, hb]
  have h2 : y = (P.bondImg t b).2 := by rw [show P.bondImg t b = P.bondEquiv t b from rfl, hb]
  subst h1 h2
  rw [P.isoForm_at_bondImg]
  simp only [SequenceOperators.piF1, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hbD : b.2 ∈ SequenceOperators.bondsOf D b.1
  · rw [Set.indicator_of_mem ((P.bondsOf_iso t D hD b).2 hbD), Set.indicator_of_mem hbD, P.isoForm_at_bondImg]
    split_ifs
    · rw [proj_neg' hG, proj_Ad hG (hW _ _)]
    · rfl
  · rw [Set.indicator_of_notMem (fun h => hbD ((P.bondsOf_iso t D hD b).1 h)), Set.indicator_of_notMem hbD]
    split_ifs
    · simp [Ad]
    · rfl

/-! ### L3: the transports as invertible linear maps; the compressed inverses -/

/-- The transport of the `0`-forms as a linear map. -/
def iso0L {n : ℕ} [NeZero n] (t : Site n) : Module.End ℂ (Form0 N n) where
  toFun := P.iso0 t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Its inverse, `λ ↦ λ ∘ r`. -/
def iso0Li {n : ℕ} [NeZero n] (t : Site n) : Module.End ℂ (Form0 N n) where
  toFun l x := l (P.apply x + t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma iso0L_mul_inv {n : ℕ} [NeZero n] (t : Site n) : (P.iso0L (N := N) t) * P.iso0Li t = 1 :=
  LinearMap.ext fun l => funext fun x =>
    show l (P.apply (P.inv (x - t)) + t) = l x by rw [apply_inv', sub_add_cancel]

lemma iso0Li_mul {n : ℕ} [NeZero n] (t : Site n) : (P.iso0Li (N := N) t) * P.iso0L t = 1 :=
  LinearMap.ext fun l => funext fun x =>
    show l (P.inv (P.apply x + t - t)) = l x by rw [add_sub_cancel_right, inv_apply']

/-- The transport of the functions on the determining set as a linear map. -/
def isoBL (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) :
    Module.End ℂ (BPt S → Mat) where
  toFun := P.isoB S hd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Its inverse. -/
def isoBLi (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) :
    Module.End ℂ (BPt S → Mat) where
  toFun μ y := μ (P.bpEquiv S hd y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma isoBL_mul_inv (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) :
    P.isoBL (N := N) S hd * P.isoBLi S hd = 1 :=
  LinearMap.ext fun μ => funext fun y =>
    show μ (P.bpEquiv S hd ((P.bpEquiv S hd).symm y)) = μ y by rw [Equiv.apply_symm_apply]

lemma isoBLi_mul (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) :
    P.isoBLi (N := N) S hd * P.isoBL S hd = 1 :=
  LinearMap.ext fun μ => funext fun y =>
    show μ ((P.bpEquiv S hd).symm (P.bpEquiv S hd y)) = μ y by rw [Equiv.symm_apply_apply]

/-- **`G' = (Δ'_𝖺)^{-1}` on `Ω_D` is transported** (`cinv_conj`: the compression and `Δ'_𝖺` commute with `r`). -/
theorem Gp_config [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {J : ℕ}
    {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (W : Config N (SequenceAverages.N0 S))
    (hs : P.SeqIso S hd W) (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S))) (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D)
    (l : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) aa D (P.iso0 t l) =
      P.iso0 t (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) W aa D l) := by
  have hPA : SequenceOperators.piF0 hG D * P.iso0L t = P.iso0L t * SequenceOperators.piF0 hG D :=
    LinearMap.ext fun l => P.piF0_iso0 hG t D hD l
  have hT : SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) aa * P.iso0L t =
      P.iso0L t * SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) W aa :=
    LinearMap.ext fun l => P.DeltaP_config S hd W hs aa l
  exact SFCov.cinv_conj (SequenceOperators.piF0 hG D)
    (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) W aa)
    (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) aa)
    (P.iso0L t) (P.iso0Li t) (P.iso0L_mul_inv t) (P.iso0Li_mul t) hPA hT l

/-- **`Q'G'²Q'^*` is transported**. -/
theorem Mop_config [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {J : ℕ}
    {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (W : Config N (SequenceAverages.N0 S))
    (hs : P.SeqIso S hd W) (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S))) (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D)
    (μ : BPt S → Mat) :
    CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) aa D)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W)) (P.isoB S hd μ) =
      P.isoB S hd (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) W aa D)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) W)
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) W) μ) := by
  simp only [CompressedInverse.Mop, LinearMap.comp_apply]
  rw [P.QpseqStar_config S hd W hs, P.Gp_config hG S hd W hs aa D hD, P.Gp_config hG S hd W hs aa D hD,
    P.Qpseq_config S hd W hs]

/-- **The block inverse on `𝐁_D` is transported**. -/
theorem blockInvD_config [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {J : ℕ}
    {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (W : Config N (SequenceAverages.N0 S))
    (hs : P.SeqIso S hd W) (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S))) (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D)
    (μ : BPt S → Mat) :
    CompressedInverse.cinv (SFBounds.piB S hG D)
        (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) aa D)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W))) (P.isoB S hd μ) =
      P.isoB S hd (CompressedInverse.cinv (SFBounds.piB S hG D)
        (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) W aa D)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) W)
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) W)) μ) := by
  have hPA : SFBounds.piB S hG D * P.isoBL S hd = P.isoBL S hd * SFBounds.piB S hG D :=
    LinearMap.ext fun μ => P.piB_isoB hG S hd D hD μ
  have hT : CompressedInverse.Mop
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) aa D)
      (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W))
      (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W)) * P.isoBL S hd =
      P.isoBL S hd * CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) W aa D)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) W)
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) W) :=
    LinearMap.ext fun μ => P.Mop_config hG S hd W hs aa D hD μ
  exact SFCov.cinv_conj (SFBounds.piB S hG D) _ _ (P.isoBL S hd) (P.isoBLi S hd) (P.isoBL_mul_inv S hd)
    (P.isoBLi_mul S hd) hPA hT μ

/-- **`P_D` is transported**. -/
theorem PsD_config [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {J : ℕ}
    {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (W : Config N (SequenceAverages.N0 S))
    (hs : P.SeqIso S hd W) (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S))) (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D)
    (l : Form0 N (SequenceAverages.N0 S)) :
    SFBounds.PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) aa D (P.iso0 t l) =
      P.iso0 t (SFBounds.PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) W aa D l) := by
  simp only [SFBounds.PsD, CompressedInverse.Xop_apply]
  rw [P.Gp_config hG S hd W hs aa D hD, P.Qpseq_config S hd W hs, P.blockInvD_config hG S hd W hs aa D hD,
    P.QpseqStar_config S hd W hs, P.Gp_config hG S hd W hs aa D hD]

/-- **`R_D = π_D - P_D` is transported**. -/
theorem RsD_config [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {J : ℕ}
    {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (W : Config N (SequenceAverages.N0 S))
    (hs : P.SeqIso S hd W) (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S))) (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D)
    (l : Form0 N (SequenceAverages.N0 S)) :
    SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) aa D (P.iso0 t l) =
      P.iso0 t (SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) W aa D l) := by
  have hP := P.PsD_config hG S hd W hs aa D hD l
  simp only [SFBounds.PsD] at hP
  simp only [SFBounds.RsD, CompressedInverse.Rop, LinearMap.sub_apply]
  rw [hP, P.piF0_iso0 hG t D hD]
  rfl

/-! ### L4: the action is invariant -/

lemma ntr_reW_conj (u W : GLN) : ntr (reW (u * W * u⁻¹)) = ntr (reW W) := by
  rw [reW_conj, ntr, trace_conj, ← ntr]

lemma reW_inv (W : GLN) : reW W⁻¹ = reW W := by
  unfold reW
  rw [inv_inv, add_comm]

lemma actionTerm_swap {n : ℕ} [NeZero n] (U : Config N n) (μ ν : Fin 4) (x : Site n) :
    actionTerm U ν μ x = actionTerm U μ ν x := by
  unfold actionTerm
  rw [plaq_swap, reW_inv]

lemma config_pos {n : ℕ} [NeZero n] (t : Site n) (U : Config N n) (κ : Fin 4) (z : Site n) (hf : P.neg κ = false) :
    P.config t U (P.σ κ) (P.apply z + t) = U κ z := by
  simp only [config, Equiv.symm_apply_apply, hf, Bool.false_eq_true, ↓reduceIte, add_sub_cancel_right, inv_apply']

lemma config_neg {n : ℕ} [NeZero n] (t : Site n) (U : Config N n) (κ : Fin 4) (z : Site n) (hf : P.neg κ = true) :
    P.config t U (P.σ κ) (P.apply z + t - unit n (P.σ κ)) = (U κ z)⁻¹ := by
  simp only [config, Equiv.symm_apply_apply, hf, ↓reduceIte,
    show P.apply z + t - unit n (P.σ κ) + unit n (P.σ κ) - t = P.apply z by abel, inv_apply']

/-- **The plaquettes of `rU`**: the image of `p_{μν}(x)` is the plaquette of the directions `(σμ, σν)` at its first
corner `Px + t - Σ_{ε = -1}e_{σ·}`; its transport is conjugate to `U(∂p)` (none or both directions reflected) or to its
inverse, so that `tr Re` is the same. -/
lemma reW_plaq_config {n : ℕ} [NeZero n] (t : Site n) (U : Config N n) (μ ν : Fin 4) (x : Site n) :
    ntr (reW (plaq (P.config t U) (P.σ μ) (P.σ ν) (P.apply x + (t - ((if P.neg μ then unit n (P.σ μ) else 0) +
      (if P.neg ν then unit n (P.σ ν) else 0)))))) = ntr (reW (plaq U μ ν x)) := by
  have hμ : P.apply (x + unit n μ) = P.apply x + (if P.neg μ then -unit n (P.σ μ) else unit n (P.σ μ)) := by
    rw [P.apply_add, P.apply_unit]
  have hν : P.apply (x + unit n ν) = P.apply x + (if P.neg ν then -unit n (P.σ ν) else unit n (P.σ ν)) := by
    rw [P.apply_add, P.apply_unit]
  cases hfμ : P.neg μ <;> cases hfν : P.neg ν <;>
    simp only [hfμ, hfν, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, sub_zero] at hμ hν ⊢
  · -- no direction reflected
    have h1 : P.config t U (P.σ μ) (P.apply x + t) = U μ x := P.config_pos t U μ x hfμ
    have h2 : P.config t U (P.σ ν) (P.apply x + t + unit n (P.σ μ)) = U ν (x + unit n μ) := by
      rw [show P.apply x + t + unit n (P.σ μ) = P.apply (x + unit n μ) + t by rw [hμ]; abel]
      exact P.config_pos t U ν _ hfν
    have h3 : P.config t U (P.σ μ) (P.apply x + t + unit n (P.σ ν)) = U μ (x + unit n ν) := by
      rw [show P.apply x + t + unit n (P.σ ν) = P.apply (x + unit n ν) + t by rw [hν]; abel]
      exact P.config_pos t U μ _ hfμ
    have h4 : P.config t U (P.σ ν) (P.apply x + t) = U ν x := P.config_pos t U ν x hfν
    rw [plaq_eq, h1, h2, h3, h4, ← plaq_eq]
  · -- `ν` reflected
    rw [show P.apply x + (t - unit n (P.σ ν)) = P.apply x + t - unit n (P.σ ν) by abel]
    have h1 : P.config t U (P.σ μ) (P.apply x + t - unit n (P.σ ν)) = U μ (x + unit n ν) := by
      rw [show P.apply x + t - unit n (P.σ ν) = P.apply (x + unit n ν) + t by rw [hν]; abel]
      exact P.config_pos t U μ _ hfμ
    have h2 : P.config t U (P.σ ν) (P.apply x + t - unit n (P.σ ν) + unit n (P.σ μ)) = (U ν (x + unit n μ))⁻¹ := by
      rw [show P.apply x + t - unit n (P.σ ν) + unit n (P.σ μ) = P.apply (x + unit n μ) + t - unit n (P.σ ν) by
        rw [hμ]; abel]
      exact P.config_neg t U ν _ hfν
    have h3 : P.config t U (P.σ μ) (P.apply x + t - unit n (P.σ ν) + unit n (P.σ ν)) = U μ x := by
      rw [sub_add_cancel]; exact P.config_pos t U μ x hfμ
    have h4 : P.config t U (P.σ ν) (P.apply x + t - unit n (P.σ ν)) = (U ν x)⁻¹ := P.config_neg t U ν x hfν
    have e : plaq (P.config t U) (P.σ μ) (P.σ ν) (P.apply x + t - unit n (P.σ ν)) =
        (U ν x)⁻¹ * (plaq U μ ν x)⁻¹ * ((U ν x)⁻¹)⁻¹ := by
      rw [plaq_eq, plaq_eq, h1, h2, h3, h4]; group
    rw [e, ntr_reW_conj, reW_inv]
  · -- `μ` reflected
    rw [show P.apply x + (t - unit n (P.σ μ)) = P.apply x + t - unit n (P.σ μ) by abel]
    have h1 : P.config t U (P.σ μ) (P.apply x + t - unit n (P.σ μ)) = (U μ x)⁻¹ := P.config_neg t U μ x hfμ
    have h2 : P.config t U (P.σ ν) (P.apply x + t - unit n (P.σ μ) + unit n (P.σ μ)) = U ν x := by
      rw [sub_add_cancel]; exact P.config_pos t U ν x hfν
    have h3 : P.config t U (P.σ μ) (P.apply x + t - unit n (P.σ μ) + unit n (P.σ ν)) = (U μ (x + unit n ν))⁻¹ := by
      rw [show P.apply x + t - unit n (P.σ μ) + unit n (P.σ ν) = P.apply (x + unit n ν) + t - unit n (P.σ μ) by
        rw [hν]; abel]
      exact P.config_neg t U μ _ hfμ
    have h4 : P.config t U (P.σ ν) (P.apply x + t - unit n (P.σ μ)) = U ν (x + unit n μ) := by
      rw [show P.apply x + t - unit n (P.σ μ) = P.apply (x + unit n μ) + t by rw [hμ]; abel]
      exact P.config_pos t U ν _ hfν
    have e : plaq (P.config t U) (P.σ μ) (P.σ ν) (P.apply x + t - unit n (P.σ μ)) =
        (U μ x)⁻¹ * (plaq U μ ν x)⁻¹ * ((U μ x)⁻¹)⁻¹ := by
      rw [plaq_eq, plaq_eq, h1, h2, h3, h4]; group
    rw [e, ntr_reW_conj, reW_inv]
  · -- both reflected
    rw [show P.apply x + (t - (unit n (P.σ μ) + unit n (P.σ ν))) =
      P.apply x + t - unit n (P.σ μ) - unit n (P.σ ν) by abel]
    have h1 : P.config t U (P.σ μ) (P.apply x + t - unit n (P.σ μ) - unit n (P.σ ν)) = (U μ (x + unit n ν))⁻¹ := by
      rw [show P.apply x + t - unit n (P.σ μ) - unit n (P.σ ν) = P.apply (x + unit n ν) + t - unit n (P.σ μ) by
        rw [hν]; abel]
      exact P.config_neg t U μ _ hfμ
    have h2 : P.config t U (P.σ ν) (P.apply x + t - unit n (P.σ μ) - unit n (P.σ ν) + unit n (P.σ μ)) =
        (U ν x)⁻¹ := by
      rw [show P.apply x + t - unit n (P.σ μ) - unit n (P.σ ν) + unit n (P.σ μ) = P.apply x + t - unit n (P.σ ν) by
        abel]
      exact P.config_neg t U ν x hfν
    have h3 : P.config t U (P.σ μ) (P.apply x + t - unit n (P.σ μ) - unit n (P.σ ν) + unit n (P.σ ν)) =
        (U μ x)⁻¹ := by
      rw [sub_add_cancel]; exact P.config_neg t U μ x hfμ
    have h4 : P.config t U (P.σ ν) (P.apply x + t - unit n (P.σ μ) - unit n (P.σ ν)) = (U ν (x + unit n μ))⁻¹ := by
      rw [show P.apply x + t - unit n (P.σ μ) - unit n (P.σ ν) = P.apply (x + unit n μ) + t - unit n (P.σ ν) by
        rw [hμ]; abel]
      exact P.config_neg t U ν _ hfν
    have e : plaq (P.config t U) (P.σ μ) (P.σ ν) (P.apply x + t - unit n (P.σ μ) - unit n (P.σ ν)) =
        ((U μ (x + unit n ν))⁻¹ * (U ν x)⁻¹) * plaq U μ ν x * ((U μ (x + unit n ν))⁻¹ * (U ν x)⁻¹)⁻¹ := by
      rw [plaq_eq, plaq_eq, h1, h2, h3, h4]; group
    rw [e, ntr_reW_conj]

/-- The action as a sum over the ordered pairs of directions `μ < ν`, the sites inside. -/
lemma action_eq_pairs {n : ℕ} [NeZero n] (U : Config N n) :
    action U = ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ∑ x : Site n, actionTerm U μ ν x else 0 := by
  unfold action
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs <;> simp

/-- Twice the action is the sum over the ordered pairs of distinct directions (`actionTerm_swap`). -/
lemma two_action {n : ℕ} [NeZero n] (U : Config N n) :
    2 * action U = ∑ μ : Fin 4, ∑ ν : Fin 4, if μ ≠ ν then ∑ x : Site n, actionTerm U μ ν x else 0 := by
  have hs : ∀ μ ν : Fin 4, ∑ x : Site n, actionTerm U ν μ x = ∑ x : Site n, actionTerm U μ ν x :=
    fun μ ν => Finset.sum_congr rfl fun x _ => actionTerm_swap U μ ν x
  have h1 : ∀ μ ν : Fin 4, (if μ ≠ ν then ∑ x : Site n, actionTerm U μ ν x else 0) =
      (if μ < ν then ∑ x : Site n, actionTerm U μ ν x else 0) +
        (if ν < μ then ∑ x : Site n, actionTerm U ν μ x else 0) := by
    intro μ ν
    rcases lt_trichotomy μ ν with h | rfl | h
    · rw [if_pos h.ne, if_pos h, if_neg (not_lt.2 h.le), add_zero]
    · simp
    · rw [if_pos h.ne', if_neg (not_lt.2 h.le), if_pos h, zero_add, hs]
  rw [Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => h1 μ ν]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun μ ν => if ν < μ then ∑ x : Site n, actionTerm U ν μ x else 0), action_eq_pairs,
    two_mul]

/-- **The action is invariant under the isometries**: `A(rU) = A(U)` (the ordered pairs of directions permuted by
`σ`, the sites by `x ↦ Px + t - c`, `reW_plaq_config`). -/
theorem action_config {n : ℕ} [NeZero n] (t : Site n) (U : Config N n) : action (P.config t U) = action U := by
  have key : 2 * action (P.config t U) = 2 * action U := by
    rw [two_action, two_action]
    refine (Equiv.sum_comp P.σ _).symm.trans (Finset.sum_congr rfl fun μ _ => ?_)
    refine (Equiv.sum_comp P.σ _).symm.trans (Finset.sum_congr rfl fun ν _ => ?_)
    by_cases h : μ = ν
    · subst h; simp
    · rw [if_pos (fun e => h (P.σ.injective e)), if_pos h]
      refine (Fintype.sum_equiv (P.siteEquiv (t - ((if P.neg μ then unit n (P.σ μ) else 0) +
        (if P.neg ν then unit n (P.σ ν) else 0)))) _ _ fun x => ?_).symm
      simp only [siteEquiv, Equiv.coe_fn_mk, actionTerm]
      rw [P.reW_plaq_config t U μ ν x]
  exact mul_left_cancel₀ two_ne_zero key

/-! ### L4: the second-order coefficient of the action and the Hessian -/

lemma le_zero_of_le_eps {x M : ℝ} (hM : 0 < M) (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → x ≤ ε * M) : x ≤ 0 := by
  by_contra hx
  push_neg at hx
  have hε : 0 < min 1 (x / (2 * M)) := lt_min one_pos (by positivity)
  have h1 := h _ hε (min_le_left _ _)
  have h2 : min 1 (x / (2 * M)) * M ≤ x / (2 * M) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
  have h3 : x / (2 * M) * M = x / 2 := by field_simp
  linarith

/-- **The coefficients of an expansion of the second order are unique**: if `g(s) - sc₁ - (s²/2)c₂` and
`g(s) - sd₁ - (s²/2)d₂` are both `O(|s|³)` on the unit disc, then `c₁ = d₁` and `c₂ = d₂` (along `s = ε ∈ (0, 1]`). -/
lemma taylor2_unique {g : ℂ → ℂ} {c1 c2 d1 d2 : ℂ} {K K' : ℝ}
    (h1 : ∀ s : ℂ, ‖s‖ ≤ 1 → ‖g s - s * c1 - s ^ 2 / 2 * c2‖ ≤ K * ‖s‖ ^ 3)
    (h2 : ∀ s : ℂ, ‖s‖ ≤ 1 → ‖g s - s * d1 - s ^ 2 / 2 * d2‖ ≤ K' * ‖s‖ ^ 3) : c1 = d1 ∧ c2 = d2 := by
  have hnorm : ∀ ε : ℝ, 0 < ε → ‖(ε : ℂ)‖ = ε := fun ε hε => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  have hab : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ‖(ε : ℂ) * (c1 - d1) + (ε : ℂ) ^ 2 * ((c2 - d2) / 2)‖ ≤ (K + K') * ε ^ 3 := by
    intro ε hε hε1
    have e : (ε : ℂ) * (c1 - d1) + (ε : ℂ) ^ 2 * ((c2 - d2) / 2) =
        (g ε - ε * d1 - (ε : ℂ) ^ 2 / 2 * d2) - (g ε - ε * c1 - (ε : ℂ) ^ 2 / 2 * c2) := by ring
    rw [e]
    have h3 := norm_sub_le (g ε - ε * d1 - (ε : ℂ) ^ 2 / 2 * d2) (g ε - ε * c1 - (ε : ℂ) ^ 2 / 2 * c2)
    have k1 := h1 ε (by rw [hnorm ε hε]; exact hε1)
    have k2 := h2 ε (by rw [hnorm ε hε]; exact hε1)
    rw [hnorm ε hε] at k1 k2
    linarith
  have ha0 : c1 - d1 = 0 := by
    have hM : 0 < |K + K'| + ‖(c2 - d2) / 2‖ + 1 := by positivity
    have := le_zero_of_le_eps (x := ‖c1 - d1‖) hM fun ε hε hε1 => by
      have h := hab ε hε hε1
      have e1 : ‖(ε : ℂ) * (c1 - d1)‖ = ε * ‖c1 - d1‖ := by rw [norm_mul, hnorm ε hε]
      have e2 : ‖(ε : ℂ) ^ 2 * ((c2 - d2) / 2)‖ = ε ^ 2 * ‖(c2 - d2) / 2‖ := by
        rw [norm_mul, norm_pow, hnorm ε hε]
      have h3 := norm_sub_le ((ε : ℂ) * (c1 - d1) + (ε : ℂ) ^ 2 * ((c2 - d2) / 2)) ((ε : ℂ) ^ 2 * ((c2 - d2) / 2))
      rw [add_sub_cancel_right, e1, e2] at h3
      have h4 : ε * ‖c1 - d1‖ ≤ ε * ((K + K') * ε ^ 2 + ε * ‖(c2 - d2) / 2‖) := by nlinarith
      have h5 : ‖c1 - d1‖ ≤ (K + K') * ε ^ 2 + ε * ‖(c2 - d2) / 2‖ := le_of_mul_le_mul_left h4 hε
      have h6 : (K + K') * ε ^ 2 ≤ |K + K'| * ε := by
        have h7 : (K + K') * ε ^ 2 ≤ |K + K'| * ε ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        have h8 : |K + K'| * ε ^ 2 ≤ |K + K'| * ε := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
        linarith
      nlinarith [norm_nonneg ((c2 - d2) / 2)]
    exact norm_le_zero_iff.1 this
  have hb0 : (c2 - d2) / 2 = 0 := by
    have hM : 0 < |K + K'| + 1 := by positivity
    have := le_zero_of_le_eps (x := ‖(c2 - d2) / 2‖) hM fun ε hε hε1 => by
      have h := hab ε hε hε1
      rw [ha0, mul_zero, zero_add, norm_mul, norm_pow, hnorm ε hε] at h
      have h4 : ε ^ 2 * ‖(c2 - d2) / 2‖ ≤ ε ^ 2 * ((K + K') * ε) := by nlinarith
      have h5 : ‖(c2 - d2) / 2‖ ≤ (K + K') * ε := le_of_mul_le_mul_left h4 (by positivity)
      nlinarith [le_abs_self (K + K')]
    exact norm_le_zero_iff.1 this
  refine ⟨sub_eq_zero.1 ha0, sub_eq_zero.1 ((div_eq_zero_iff.1 hb0).resolve_right two_ne_zero)⟩

lemma expMul_eq_moveC {n : ℕ} [NeZero n] (a : ℂ) (B : Form1 N n) (U : Config N n) :
    expMul a B U = moveC U (a • B) := by
  funext μ x
  simp only [expMul, moveC, Pi.smul_apply, smul_smul]

/-- `r(e^{isaA}U) = e^{isaA'}rU`. -/
lemma config_expMul {n : ℕ} [NeZero n] (a s : ℂ) (t : Site n) (U : Config N n) (A : Form1 N n) :
    P.config t (expMul a (s • A) U) = expMul a (s • RetainedUnit.isoForm P t U A) (P.config t U) := by
  rw [expMul_eq_moveC, expMul_eq_moveC, P.moveC_config, ← P.isoFormL_apply, map_smul, map_smul, P.isoFormL_apply]

/-- The transport of a form with values in `𝔤^c` at a configuration with values in `G^c` has values in `𝔤^c`. -/
lemma isoForm_lieC [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] (t : Site n)
    (U : Config N n) (hU : ∀ μ x, U μ x ∈ G.complexified) (A : Form1 N n) (hA : ∀ μ x, A μ x ∈ G.lieC) :
    ∀ μ x, RetainedUnit.isoForm P t U A μ x ∈ G.lieC := by
  intro μ x
  simp only [RetainedUnit.isoForm, form]
  split_ifs
  · exact (GaugeGroup.mem_lieCSubmodule hG).1 (neg_mem ((GaugeGroup.mem_lieCSubmodule hG).2
      (GaugeGroup.Ad_mem_lieC hG (inv_mem (hU _ _)) (hA _ _))))
  · exact hA _ _

lemma config_mem {G : GaugeGroup N} {n : ℕ} [NeZero n] (t : Site n) (U : Config N n)
    (hU : ∀ μ x, U μ x ∈ G.complexified) : ∀ μ x, P.config t U μ x ∈ G.complexified := by
  intro μ x
  simp only [config]
  split_ifs
  · exact inv_mem (hU _ _)
  · exact hU _ _

/-- **The quadratic form of the Hessian is transported**: `⟨A', Δ(rU)A'⟩ = ⟨A, Δ(U)A⟩` for `A` with values in `𝔤^c`,
both being the coefficient of `s²/2` in the expansion of `s ↦ A(e^{isaA}U) - A(U)` (`action_expansion_hessOp`,
`config_expMul`, `action_config`, `taylor2_unique`). -/
theorem hessQuad_config [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0)
    (t : Site n) (U : Config N n) (hU : ∀ μ x, U μ x ∈ G.complexified) (A : Form1 N n)
    (hA : ∀ μ x, A μ x ∈ G.lieC) :
    pair1 a (RetainedUnit.isoForm P t U A) (hessOp a hG (P.config t U) (RetainedUnit.isoForm P t U A)) =
      pair1 a A (hessOp a hG U A) := by
  obtain ⟨K, hK⟩ := action_expansion_hessOp a hG ha hU hA
  obtain ⟨K', hK'⟩ := action_expansion_hessOp a hG ha (P.config_mem t U hU) (P.isoForm_lieC hG t U hU A hA)
  have hK'' : ∀ s : ℂ, ‖s‖ ≤ 1 → ‖(action (expMul a (s • A) U) - action U) -
      s * pair1 a (RetainedUnit.isoForm P t U A) (current a hG (P.config t U)) -
      s ^ 2 / 2 * pair1 a (RetainedUnit.isoForm P t U A) (hessOp a hG (P.config t U) (RetainedUnit.isoForm P t U A))‖ ≤
        K' * ‖s‖ ^ 3 := by
    intro s hs
    have h := hK' s hs
    rwa [← P.config_expMul, P.action_config, P.action_config] at h
  exact (taylor2_unique (g := fun s => action (expMul a (s • A) U) - action U) hK'' hK).2

/-- `⟨C, Δ(U)B⟩`. -/
def hessBF [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n)
    (B C : Form1 N n) : ℂ :=
  pair1 a C (hessOp a hG U B)

lemma pair1_add_right {n : ℕ} [NeZero n] (a : ℂ) (C X Y : Form1 N n) :
    pair1 a C (X + Y) = pair1 a C X + pair1 a C Y := by
  unfold pair1 pair0
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.add_apply, Pi.add_apply, mul_add, ntr_add', mul_add]

lemma pair1_add_left {n : ℕ} [NeZero n] (a : ℂ) (X Y C : Form1 N n) :
    pair1 a (X + Y) C = pair1 a X C + pair1 a Y C := by
  unfold pair1 pair0
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.add_apply, Pi.add_apply, add_mul, ntr_add', mul_add]

lemma pair2_comm {n : ℕ} [NeZero n] (a : ℂ) (F F' : Form2 N n) : pair2 a F F' = pair2 a F' F := by
  unfold pair2 pair0
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · exact Finset.sum_congr rfl fun x _ => by rw [ntr_mul_comm]
  · rfl

lemma D1_anti {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (B : Form1 N n) :
    ∀ μ ν, μ ≠ ν → D1 a U B ν μ = fun x => -D1 a U B μ ν x := by
  intro μ ν _
  funext x
  simp only [D1, neg_sub]

/-- `⟨C, Δ(U)B⟩ = ⟨D_UC, D_UB⟩ + β(B, C)` for `C` with values in `𝔤^c`. -/
lemma hessBF_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0)
    (U : Config N n) (B C : Form1 N n) (hC : ∀ μ x, C μ x ∈ G.lieC) :
    hessBF hG a U B C = pair2 a (D1 a U C) (D1 a U B) + hessBil a B C U := by
  unfold hessBF
  rw [hessOp, pair1_add_right, pair1_hessOp' a hG ha U B hC, pair2_D1 a U C (D1 a U B) (D1_anti a U B)]

lemma hessBF_symm [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0)
    (U : Config N n) (B C : Form1 N n) (hB : ∀ μ x, B μ x ∈ G.lieC) (hC : ∀ μ x, C μ x ∈ G.lieC) :
    hessBF hG a U B C = hessBF hG a U C B := by
  rw [hessBF_eq hG ha U B C hC, hessBF_eq hG ha U C B hB, pair2_comm, hessBil_comm]

lemma hessBF_add_left [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0)
    (U : Config N n) (B B' C : Form1 N n) :
    hessBF hG a U (B + B') C = hessBF hG a U B C + hessBF hG a U B' C := by
  unfold hessBF
  rw [show hessOp a hG U (B + B') = hessOp a hG U B + hessOp a hG U B' from (hessLin a hG ha U).map_add B B',
    pair1_add_right]

lemma hessBF_add_right [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] (a : ℂ)
    (U : Config N n) (B C C' : Form1 N n) :
    hessBF hG a U B (C + C') = hessBF hG a U B C + hessBF hG a U B C' := by
  unfold hessBF
  rw [pair1_add_left]

/-- **The bilinear form of the Hessian is transported** on the forms with values in `𝔤^c` (`hessQuad_config`, by
polarisation, the form being symmetric there). -/
theorem hessBF_config [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0)
    (t : Site n) (U : Config N n) (hU : ∀ μ x, U μ x ∈ G.complexified) (B C : Form1 N n)
    (hB : ∀ μ x, B μ x ∈ G.lieC) (hC : ∀ μ x, C μ x ∈ G.lieC) :
    hessBF hG a (P.config t U) (RetainedUnit.isoForm P t U B) (RetainedUnit.isoForm P t U C) = hessBF hG a U B C := by
  have hBC : ∀ μ x, (B + C) μ x ∈ G.lieC := fun μ x =>
    (GaugeGroup.mem_lieCSubmodule hG).1 (add_mem ((GaugeGroup.mem_lieCSubmodule hG).2 (hB μ x))
      ((GaugeGroup.mem_lieCSubmodule hG).2 (hC μ x)))
  have hB' := P.isoForm_lieC hG t U hU B hB
  have hC' := P.isoForm_lieC hG t U hU C hC
  have e1 : hessBF hG a (P.config t U) (RetainedUnit.isoForm P t U B + RetainedUnit.isoForm P t U C)
      (RetainedUnit.isoForm P t U B + RetainedUnit.isoForm P t U C) = hessBF hG a U (B + C) (B + C) := by
    have h := P.hessQuad_config hG ha t U hU (B + C) hBC
    rw [show RetainedUnit.isoForm P t U (B + C) = RetainedUnit.isoForm P t U B + RetainedUnit.isoForm P t U C from
      (P.isoFormL t U).map_add B C] at h
    exact h
  have e2 : hessBF hG a (P.config t U) (RetainedUnit.isoForm P t U B) (RetainedUnit.isoForm P t U B) =
      hessBF hG a U B B := P.hessQuad_config hG ha t U hU B hB
  have e3 : hessBF hG a (P.config t U) (RetainedUnit.isoForm P t U C) (RetainedUnit.isoForm P t U C) =
      hessBF hG a U C C := P.hessQuad_config hG ha t U hU C hC
  have x1 : hessBF hG a (P.config t U) (RetainedUnit.isoForm P t U B + RetainedUnit.isoForm P t U C)
      (RetainedUnit.isoForm P t U B + RetainedUnit.isoForm P t U C) =
      hessBF hG a (P.config t U) (RetainedUnit.isoForm P t U B) (RetainedUnit.isoForm P t U B) +
        2 * hessBF hG a (P.config t U) (RetainedUnit.isoForm P t U B) (RetainedUnit.isoForm P t U C) +
          hessBF hG a (P.config t U) (RetainedUnit.isoForm P t U C) (RetainedUnit.isoForm P t U C) := by
    rw [hessBF_add_left hG ha, hessBF_add_right, hessBF_add_right,
      hessBF_symm hG ha (P.config t U) (RetainedUnit.isoForm P t U C) (RetainedUnit.isoForm P t U B) hC' hB']
    ring
  have x2 : hessBF hG a U (B + C) (B + C) = hessBF hG a U B B + 2 * hessBF hG a U B C + hessBF hG a U C C := by
    rw [hessBF_add_left hG ha, hessBF_add_right, hessBF_add_right, hessBF_symm hG ha U C B hC hB]
    ring
  have h2 : 2 * hessBF hG a (P.config t U) (RetainedUnit.isoForm P t U B) (RetainedUnit.isoForm P t U C) =
      2 * hessBF hG a U B C := by
    linear_combination e1 - e2 - e3 - x1 + x2
  exact mul_left_cancel₀ two_ne_zero h2

/-! ### L4: the compressed Hessian, `Δ_{𝖺,D}`, `G_D` -/

lemma lieC_zero [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) : (0 : Mat) ∈ G.lieC :=
  (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)

lemma single1_mem [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] (μ : Fin 4) (x : Site n)
    {Z : Mat} (hZ : Z ∈ G.lieC) : ∀ ν y, single1 μ x Z ν y ∈ G.lieC := by
  intro ν y
  by_cases hν : ν = μ
  · subst hν
    by_cases hy : y = x
    · subst hy; simp only [single1, Pi.single_eq_same]; exact hZ
    · simp only [single1, Pi.single_eq_same, Pi.single_eq_of_ne hy]; exact lieC_zero hG
  · simp only [single1, Pi.single_eq_of_ne hν, Pi.zero_apply]; exact lieC_zero hG

lemma pair1_single1 {n : ℕ} [NeZero n] (a : ℂ) (μ : Fin 4) (x : Site n) (Z : Mat) (X : Form1 N n) :
    pair1 a (single1 μ x Z) X = a ^ 4 * ntr (Z * X μ x) := by
  unfold pair1 pair0
  rw [Finset.sum_eq_single μ]
  · rw [Finset.sum_eq_single x]
    · simp only [single1, Pi.single_eq_same]
    · intro y _ hy
      simp only [single1, Pi.single_eq_same, Pi.single_eq_of_ne hy, zero_mul, ntr, Matrix.trace_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ x) h
  · intro ν _ hν
    simp only [single1, Pi.single_eq_of_ne hν, Pi.zero_apply, zero_mul, ntr, Matrix.trace_zero, mul_zero,
      Finset.sum_const_zero]
  · intro h; exact absurd (Finset.mem_univ μ) h

lemma pair1_sub_right {n : ℕ} [NeZero n] (a : ℂ) (C X Y : Form1 N n) :
    pair1 a C (X - Y) = pair1 a C X - pair1 a C Y := by
  unfold pair1 pair0
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.sub_apply, Pi.sub_apply, Matrix.mul_sub, ntr_sub, mul_sub]

/-- A matrix orthogonal to `𝔤^c` under `tr ZY` has no component in `𝔤^c` (`proj_eq`, `𝔤^c` closed under `*`). -/
lemma proj_zero_of_orth [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (Y : Mat)
    (h : ∀ Z ∈ G.lieC, ntr (Z * Y) = 0) : piProj hG Y = 0 :=
  proj_eq hG (lieC_zero hG) fun Z hZ => by
    rw [sub_zero]
    exact h _ (GaugeGroup.conjTranspose_mem_lieC hZ)

/-- Every form with values in `𝔤^c` is the transport of a form with values in `𝔤^c`. -/
lemma isoForm_preimage_lieC [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] (t : Site n)
    (U : Config N n) (hU : ∀ μ x, U μ x ∈ G.complexified) (C' : Form1 N n) (hC' : ∀ μ x, C' μ x ∈ G.lieC) :
    ∃ C, RetainedUnit.isoForm P t U C = C' ∧ ∀ μ x, C μ x ∈ G.lieC := by
  have hCC : RetainedUnit.isoForm P t U ((P.isoFormCLE t U).symm C') = C' := by
    rw [← isoFormCLE_apply, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨(P.isoFormCLE t U).symm C', hCC, fun μ x => ?_⟩
  have e := P.isoForm_at_bondImg t U ((P.isoFormCLE t U).symm C') (μ, x)
  rw [hCC] at e
  simp only at e
  split_ifs at e with hf
  · have h : (P.isoFormCLE t U).symm C' μ x = Ad (U μ x)⁻¹⁻¹ (-C' (P.bondImg t (μ, x)).1 (P.bondImg t (μ, x)).2) := by
      rw [e, neg_neg, Ad_inv_Ad]
    rw [h]
    exact GaugeGroup.Ad_mem_lieC hG (inv_mem (inv_mem (hU _ _)))
      ((GaugeGroup.mem_lieCSubmodule hG).1 (neg_mem ((GaugeGroup.mem_lieCSubmodule hG).2 (hC' _ _))))
  · rw [← e]; exact hC' _ _

/-- **The compressed Hessian is transported** on the forms with values in `𝔤^c`: `π_DΔ(rU)B' = (π_DΔ(U)B)'`, since
`Δ(rU)B' - (Δ(U)B)'` is orthogonal to every form with values in `𝔤^c` (`hessBF_config`, `pairForm1_isoForm`), so that
its compression vanishes (`proj_zero_of_orth` at the forms `δ_{μ,x}Z`). -/
theorem hessOp_compress_config [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] {a : ℂ}
    (ha : a ≠ 0) (t : Site n) (U : Config N n) (hU : ∀ μ x, U μ x ∈ G.complexified) (D : Set (Site n))
    (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D) (B : Form1 N n) (hB : ∀ μ x, B μ x ∈ G.lieC) :
    SequenceOperators.piF1 hG D (hessOp a hG (P.config t U) (RetainedUnit.isoForm P t U B)) =
      RetainedUnit.isoForm P t U (SequenceOperators.piF1 hG D (hessOp a hG U B)) := by
  have horth : ∀ C', (∀ μ x, C' μ x ∈ G.lieC) → pair1 a C' (hessOp a hG (P.config t U)
      (RetainedUnit.isoForm P t U B) - RetainedUnit.isoForm P t U (hessOp a hG U B)) = 0 := by
    intro C' hC'
    obtain ⟨C, rfl, hC⟩ := P.isoForm_preimage_lieC hG t U hU C' hC'
    have e1 : pair1 a (RetainedUnit.isoForm P t U C) (RetainedUnit.isoForm P t U (hessOp a hG U B)) =
        pair1 a C (hessOp a hG U B) := by
      rw [← ConcretePairing.pairForm1_apply, ← ConcretePairing.pairForm1_apply, P.pairForm1_isoForm]
    have e2 := P.hessBF_config hG ha t U hU B C hB hC
    unfold hessBF at e2
    rw [pair1_sub_right, e2, e1, sub_self]
  have hX : SequenceOperators.piF1 hG D (hessOp a hG (P.config t U) (RetainedUnit.isoForm P t U B) -
      RetainedUnit.isoForm P t U (hessOp a hG U B)) = 0 := by
    funext μ x
    simp only [SequenceOperators.piF1, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hx : x ∈ SequenceOperators.bondsOf D μ
    · rw [Set.indicator_of_mem hx]
      refine proj_zero_of_orth hG _ fun Z hZ => ?_
      have h := horth (single1 μ x Z) (single1_mem hG μ x hZ)
      rw [pair1_single1] at h
      exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero 4 ha)
    · rw [Set.indicator_of_notMem hx]
      rfl
  rw [← P.piF1_isoForm hG t U (fun μ x => inv_mem (hU μ x)) D hD]
  rw [map_sub] at hX
  exact sub_eq_zero.1 hX

/-- The compressions take values in `𝔤^c`. -/
lemma piF1_mem [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] (D : Set (Site n))
    (A : Form1 N n) : ∀ μ x, SequenceOperators.piF1 hG D A μ x ∈ G.lieC := by
  intro μ x
  simp only [SequenceOperators.piF1, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hx : x ∈ SequenceOperators.bondsOf D μ
  · rw [Set.indicator_of_mem hx]; exact proj_mem hG _
  · rw [Set.indicator_of_notMem hx]; exact lieC_zero hG

/-- **`Δ_{𝖺,D}` compressed is transported** on the forms with values in `𝔤^c` (the Hessian compressed,
`hessOp_compress_config`; `DR_DD^*` and `Q^*𝖺Q` transported). -/
theorem DeltaAD_compress_config [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {J : ℕ}
    {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (W : Config N (SequenceAverages.N0 S))
    (hs : P.SeqIso S hd W) (hW : ∀ μ x, W μ x ∈ G.complexified) (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S)))
    (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (B : Form1 N (SequenceAverages.N0 S)) (hB : ∀ μ x, B μ x ∈ G.lieC) :
    SequenceOperators.piF1 hG D (SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) aa D ha
        (RetainedUnit.isoForm P t W B)) =
      RetainedUnit.isoForm P t W (SequenceOperators.piF1 hG D
        (SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) W aa D ha B)) := by
  have hW' : ∀ μ x, (W μ x)⁻¹ ∈ G.complexified := fun μ x => inv_mem (hW μ x)
  simp only [SFBounds.DeltaAD, LinearMap.add_apply, LinearMap.comp_apply, map_add]
  have h1 : SequenceOperators.piF1 hG D (hessLin ((SequenceAverages.a0 S : ℝ) : ℂ) hG ha (P.config t W)
      (RetainedUnit.isoForm P t W B)) = RetainedUnit.isoForm P t W (SequenceOperators.piF1 hG D
        (hessLin ((SequenceAverages.a0 S : ℝ) : ℂ) hG ha W B)) :=
    P.hessOp_compress_config hG ha t W hW D hD B hB
  have h2 : SequenceOperators.D0L ((SequenceAverages.a0 S : ℝ) : ℂ) (P.config t W)
      (SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) aa D
        (SequenceOperators.Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) (P.config t W) (RetainedUnit.isoForm P t W B))) =
      RetainedUnit.isoForm P t W (SequenceOperators.D0L ((SequenceAverages.a0 S : ℝ) : ℂ) W
        (SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) W aa D
          (SequenceOperators.Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) W B))) := by
    rw [P.Ds1_config (a0_pos S), P.RsD_config hG S hd W hs aa D hD, SequenceOperators.D0L_apply, P.D0_config]
    rfl
  rw [h1, h2, P.constraintOp_config S hd W hs, P.piF1_isoForm hG t W hW' D hD, P.piF1_isoForm hG t W hW' D hD]
  simp only [← P.isoFormL_apply, map_add]

/-- `cinv Π T` depends on `T` only through `ΠTΠ`. -/
lemma cinv_compress {V : Type*} [AddCommGroup V] [Module ℂ V] (Pr T : Module.End ℂ V) (hP : Pr * Pr = Pr) :
    CompressedInverse.cinv Pr T = CompressedInverse.cinv Pr (Pr * T * Pr) := by
  have h : Pr * (Pr * T * Pr) * Pr = Pr * T * Pr := by
    calc Pr * (Pr * T * Pr) * Pr = (Pr * Pr) * T * (Pr * Pr) := by simp only [mul_assoc]
      _ = Pr * T * Pr := by rw [hP]
  unfold CompressedInverse.cinv CompressedInverse.ckern
  rw [h]

/-- **`G_D = (Δ_{𝖺,D})^{-1}` on the compressed `1`-forms is transported** (`cinv_compress`, `cinv_conj` with the
compressed `Δ_{𝖺,D}`). -/
theorem GsD_config [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {J : ℕ}
    {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (W : Config N (SequenceAverages.N0 S))
    (hs : P.SeqIso S hd W) (hW : ∀ μ x, W μ x ∈ G.complexified) (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S)))
    (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (B : Form1 N (SequenceAverages.N0 S)) :
    SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) aa D ha (RetainedUnit.isoForm P t W B) =
      RetainedUnit.isoForm P t W (SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) W aa D ha B) := by
  have hW' : ∀ μ x, (W μ x)⁻¹ ∈ G.complexified := fun μ x => inv_mem (hW μ x)
  have hP : SequenceOperators.piF1 hG D * SequenceOperators.piF1 hG D = SequenceOperators.piF1 (N := N) hG D :=
    LinearMap.ext fun A => SequenceOperators.piF1_idem hG D A
  let E : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) := (P.isoFormL t W).toLinearMap
  let Ei : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) := (P.isoFormCLE t W).symm.toLinearEquiv.toLinearMap
  have h1 : E * Ei = 1 := LinearMap.ext fun A => (P.isoFormCLE t W).apply_symm_apply A
  have h2 : Ei * E = 1 := LinearMap.ext fun A => (P.isoFormCLE t W).symm_apply_apply A
  have hPA : SequenceOperators.piF1 hG D * E = E * SequenceOperators.piF1 hG D :=
    LinearMap.ext fun A => P.piF1_isoForm hG t W hW' D hD A
  have hT : (SequenceOperators.piF1 hG D *
      SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) aa D ha *
        SequenceOperators.piF1 hG D) * E =
      E * (SequenceOperators.piF1 hG D * SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) W aa D ha *
        SequenceOperators.piF1 hG D) := by
    refine LinearMap.ext fun A => ?_
    show SequenceOperators.piF1 hG D (SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W)
        aa D ha (SequenceOperators.piF1 hG D (RetainedUnit.isoForm P t W A))) =
      RetainedUnit.isoForm P t W (SequenceOperators.piF1 hG D (SFBounds.DeltaAD S hG (fun _ => True)
        (fun W => LogM (W : Mat)) W aa D ha (SequenceOperators.piF1 hG D A)))
    rw [P.piF1_isoForm hG t W hW' D hD,
      P.DeltaAD_compress_config hG S hd W hs hW aa D hD ha _ (piF1_mem hG D A)]
  unfold SFBounds.GsD
  rw [cinv_compress _ _ hP, cinv_compress _ (SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) W aa D ha)
    hP]
  exact SFCov.cinv_conj (SequenceOperators.piF1 hG D)
    (SequenceOperators.piF1 hG D * SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) W aa D ha *
      SequenceOperators.piF1 hG D)
    (SequenceOperators.piF1 hG D *
      SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) aa D ha *
        SequenceOperators.piF1 hG D) E Ei h1 h2 hPA hT B

/-! ### L5: the gauge function, the gauge projections, the defects, `Δ_π`, `G_π` -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "dat[" V "," J "," D "]" =>
  (⟨fun _ => True, fun W => LogM (W : Mat), V, J, 1, D⟩ : PairConcrete.Data S N)

/-- **The gauge function `Λ = G'R_DD^*` is transported**: `Λ_{rW}(A') = r(Λ_W A)`. -/
theorem gaugeFunction_config [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {J : ℕ}
    {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (W : Config N (SequenceAverages.N0 S))
    (hs : P.SeqIso S hd W) (D : Set (Site (SequenceAverages.N0 S))) (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D)
    (Jf Jf' : Form1 N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) :
    PairConcrete.dirichletGaugeFunction S hG dat[P.config t W, Jf', D] (RetainedUnit.isoForm P t W A) =
      P.iso0 t (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D] A) := by
  show SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) 1 D
      (SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) 1 D
        (SequenceOperators.Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) (P.config t W) (RetainedUnit.isoForm P t W A))) =
    P.iso0 t (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) W 1 D
      (SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) W 1 D
        (SequenceOperators.Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) W A)))
  rw [P.Ds1_config (a0_pos S), P.RsD_config hG S hd W hs 1 D hD, P.Gp_config hG S hd W hs 1 D hD]

/-- **The gauge projection `𝒫 = 1 - DΛ` is transported**. -/
theorem Pcal_config [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {J : ℕ}
    {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (W : Config N (SequenceAverages.N0 S))
    (hs : P.SeqIso S hd W) (D : Set (Site (SequenceAverages.N0 S))) (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D)
    (Jf Jf' : Form1 N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) :
    WalkLocal.dirichletPcal hG dat[P.config t W, Jf', D] (RetainedUnit.isoForm P t W A) =
      RetainedUnit.isoForm P t W (WalkLocal.dirichletPcal hG dat[W, Jf, D] A) := by
  show RetainedUnit.isoForm P t W A - SequenceOperators.D0L ((SequenceAverages.a0 S : ℝ) : ℂ) (P.config t W)
      (PairConcrete.dirichletGaugeFunction S hG dat[P.config t W, Jf', D] (RetainedUnit.isoForm P t W A)) =
    RetainedUnit.isoForm P t W (A - SequenceOperators.D0L ((SequenceAverages.a0 S : ℝ) : ℂ) W
      (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D] A))
  rw [P.gaugeFunction_config hG S hd W hs D hD Jf Jf' A, SequenceOperators.D0L_apply, P.D0_config,
    ← P.isoFormL_apply, ← P.isoFormL_apply, ← map_sub]
  rfl

/-- **The transpose `𝒫^T = 1 - DR_DG'D^*` of the gauge projection is transported**. -/
theorem PcalT_config [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {J : ℕ}
    {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (W : Config N (SequenceAverages.N0 S))
    (hs : P.SeqIso S hd W) (D : Set (Site (SequenceAverages.N0 S))) (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D)
    (Jf Jf' : Form1 N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) :
    WalkLocal.dirichletPcalT hG dat[P.config t W, Jf', D] (RetainedUnit.isoForm P t W A) =
      RetainedUnit.isoForm P t W (WalkLocal.dirichletPcalT hG dat[W, Jf, D] A) := by
  show RetainedUnit.isoForm P t W A - SequenceOperators.D0L ((SequenceAverages.a0 S : ℝ) : ℂ) (P.config t W)
      (SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) 1 D
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) 1 D
          (SequenceOperators.Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) (P.config t W) (RetainedUnit.isoForm P t W A)))) =
    RetainedUnit.isoForm P t W (A - SequenceOperators.D0L ((SequenceAverages.a0 S : ℝ) : ℂ) W
      (SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) W 1 D
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) W 1 D
          (SequenceOperators.Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) W A))))
  rw [P.Ds1_config (a0_pos S), P.Gp_config hG S hd W hs 1 D hD, P.RsD_config hG S hd W hs 1 D hD,
    SequenceOperators.D0L_apply, P.D0_config, ← P.isoFormL_apply, ← P.isoFormL_apply, ← map_sub]
  rfl

lemma iso0_neg_first {n : ℕ} [NeZero n] (t : Site n) (l : Form0 N n) (μ : Fin 4) (z : Site n)
    (hf : P.neg μ = true) : P.iso0 t l (P.apply z + t - unit n (P.σ μ)) = l (z + unit n μ) := by
  simp only [iso0, show P.apply z + t - unit n (P.σ μ) - t = P.apply z - unit n (P.σ μ) by abel, inv_sub,
    inv_apply', P.inv_unit, Equiv.symm_apply_apply, hf, ↓reduceIte, sub_neg_eq_add]

lemma iso0_neg_second {n : ℕ} [NeZero n] (t : Site n) (l : Form0 N n) (μ : Fin 4) (z : Site n) :
    P.iso0 t l (P.apply z + t - unit n (P.σ μ) + unit n (P.σ μ)) = l z := by
  rw [sub_add_cancel, iso0_apply_iso]

lemma iso0_pos_second {n : ℕ} [NeZero n] (t : Site n) (l : Form0 N n) (μ : Fin 4) (z : Site n)
    (hf : P.neg μ = false) : P.iso0 t l (P.apply z + t + unit n (P.σ μ)) = l (z + unit n μ) := by
  simp only [iso0, show P.apply z + t + unit n (P.σ μ) - t = P.apply z + unit n (P.σ μ) by abel, inv_add,
    inv_apply', P.inv_unit, Equiv.symm_apply_apply, hf, Bool.false_eq_true, ↓reduceIte]

/-- **The defect `𝒟₁` is transported**: `𝒟₁(rλ, B') = 𝒟₁(λ, B)'` (at a reflected bond both ends exchange and
`Ad_{U(b)}` becomes `Ad_{U(b)⁻¹}`; `Ad` preserves the commutator). -/
theorem defect1_config {n : ℕ} [NeZero n] (t : Site n) (W : Config N n) (l : Form0 N n) (B : Form1 N n) :
    PairConcrete.defect1 (P.config t W) (P.iso0 t l) (RetainedUnit.isoForm P t W B) =
      RetainedUnit.isoForm P t W (PairConcrete.defect1 W l B) := by
  funext ν y
  obtain ⟨b, hb⟩ := (P.bondEquiv t).surjective (ν, y)
  have h1 : ν = (P.bondImg t b).1 := by rw [show P.bondImg t b = P.bondEquiv t b from rfl, hb]
  have h2 : y = (P.bondImg t b).2 := by rw [show P.bondImg t b = P.bondEquiv t b from rfl, hb]
  subst h1 h2
  rw [P.isoForm_at_bondImg]
  have hB := P.isoForm_at_bondImg t W B b
  obtain ⟨μ, z⟩ := b
  simp only [PairConcrete.defect1, LinearMap.mk₂_apply]
  by_cases hf : P.neg μ = true
  · simp only [bondImg, hf, ↓reduceIte] at hB ⊢
    rw [hB, P.config_neg t W μ z hf, P.iso0_neg_first t l μ z hf, P.iso0_neg_second t l μ z, Ad_sub, Ad_smul,
      Ad_smul, ← SFCov.brk_Ad, ← SFCov.brk_Ad, Ad_inv_Ad]
    simp only [brk, Matrix.mul_neg, Matrix.neg_mul]
    module
  · have hf' : P.neg μ = false := by simpa using hf
    simp only [bondImg, hf, Bool.false_eq_true, ↓reduceIte] at hB ⊢
    rw [hB, P.config_pos t W μ z hf', P.iso0_apply_iso, P.iso0_pos_second t l μ z hf']

/-- **The symmetrised defect `𝒟₃(λ, λ') + 𝒟₃(λ', λ)` is transported** (`𝒟₃` alone is not: at a reflected bond it
reads `λ` at the other end; the difference `-ia[Dλ, Dλ']` cancels in the symmetrisation). -/
theorem defect3s_config {n : ℕ} [NeZero n] (a : ℂ) (ha : a ≠ 0) (t : Site n) (W : Config N n) (l l' : Form0 N n) :
    PairConcrete.defect3 a (P.config t W) (P.iso0 t l) (P.iso0 t l') +
        PairConcrete.defect3 a (P.config t W) (P.iso0 t l') (P.iso0 t l) =
      RetainedUnit.isoForm P t W (PairConcrete.defect3 a W l l' + PairConcrete.defect3 a W l' l) := by
  funext ν y
  obtain ⟨b, hb⟩ := (P.bondEquiv t).surjective (ν, y)
  have h1 : ν = (P.bondImg t b).1 := by rw [show P.bondImg t b = P.bondEquiv t b from rfl, hb]
  have h2 : y = (P.bondImg t b).2 := by rw [show P.bondImg t b = P.bondEquiv t b from rfl, hb]
  subst h1 h2
  rw [P.isoForm_at_bondImg]
  have hD : ∀ m : Form0 N n, RetainedUnit.isoForm P t W (D0 a W m) (P.bondImg t b).1 (P.bondImg t b).2 =
      if P.neg b.1 then -Ad (W b.1 b.2)⁻¹ (D0 a W m b.1 b.2) else D0 a W m b.1 b.2 :=
    fun m => P.isoForm_at_bondImg t W (D0 a W m) b
  obtain ⟨μ, z⟩ := b
  simp only [Pi.add_apply, PairConcrete.defect3, LinearMap.mk₂_apply]
  rw [P.D0_config a t W l, P.D0_config a t W l']
  by_cases hf : P.neg μ = true
  · simp only [bondImg, hf, ↓reduceIte] at hD ⊢
    rw [hD l, hD l', P.iso0_neg_first t l μ z hf, P.iso0_neg_first t l' μ z hf]
    have k : ∀ m : Form0 N n, Ad (W μ z)⁻¹ (m z) = m (z + unit n μ) - a • Ad (W μ z)⁻¹ (D0 a W m μ z) := by
      intro m
      rw [show D0 a W m μ z = a⁻¹ • (Ad (W μ z) (m (z + unit n μ)) - m z) from rfl, Ad_smul, Ad_sub, Ad_inv_Ad,
        smul_smul, mul_inv_cancel₀ ha, one_smul]
      abel
    rw [Ad_add, Ad_neg, Ad_neg, Ad_smul, Ad_smul, ← SFCov.brk_Ad, ← SFCov.brk_Ad, k l, k l']
    simp only [brk, Matrix.mul_neg, Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    module
  · have hf' : P.neg μ = false := by simpa using hf
    simp only [bondImg, hf, Bool.false_eq_true, ↓reduceIte] at hD ⊢
    rw [hD l, hD l', P.iso0_apply_iso, P.iso0_apply_iso]

/-- `symOp` commutes with a change of variables preserving the pairing and the symmetrisation of the form. -/
lemma symOp_conj_sym {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (BE : LinearMap.BilinForm ℂ E) (hE : BE.Nondegenerate) (β β' : LinearMap.BilinForm ℂ E) (T T' : E →ₗ[ℂ] E)
    (hTT : ∀ x, T (T' x) = x) (hBE : ∀ x y, BE (T x) (T y) = BE x y)
    (hβ : ∀ x y, β' (T x) (T y) + β' (T y) (T x) = β x y + β y x) (A : E) :
    PairConcrete.symOp BE hE β' (T A) = T (PairConcrete.symOp BE hE β A) := by
  rw [← sub_eq_zero]
  refine hE.1 _ fun y => ?_
  rw [← hTT y, LinearMap.map_sub₂, PairConcrete.symOp_spec, hBE, PairConcrete.symOp_spec, hβ, sub_self]

/-- **`Δ_π` is transported** at `(rW, J')` (`symOp_conj_sym`: the gauge function, `𝒟₁` and the symmetrised `𝒟₃` are
transported, both pairings invariant). -/
theorem DeltaPi_config [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {J : ℕ}
    {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (W : Config N (SequenceAverages.N0 S))
    (hs : P.SeqIso S hd W) (D : Set (Site (SequenceAverages.N0 S))) (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D)
    (Jf : Form1 N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) :
    PairConcrete.dirichletDeltaPi S hG dat[P.config t W, RetainedUnit.isoForm P t W Jf, D]
        (RetainedUnit.isoForm P t W A) =
      RetainedUnit.isoForm P t W (PairConcrete.dirichletDeltaPi S hG dat[W, Jf, D] A) := by
  rw [PairConcrete.dirichletDeltaPi, PairConcrete.dirichletDeltaPi, WalkLocal.deltaPiFor_eq', WalkLocal.deltaPiFor_eq']
  refine symOp_conj_sym _ _ _ _ (P.isoFormL t W).toLinearMap (P.isoFormCLE t W).symm.toLinearEquiv.toLinearMap
    (fun x => (P.isoFormCLE t W).apply_symm_apply x) (fun x y => P.pairForm1_isoForm t W _ x y) (fun x y => ?_) A
  show WalkLocal.betaPiFor' dat[P.config t W, RetainedUnit.isoForm P t W Jf, D]
      (PairConcrete.dirichletGaugeFunction S hG dat[P.config t W, RetainedUnit.isoForm P t W Jf, D])
      (RetainedUnit.isoForm P t W x) (RetainedUnit.isoForm P t W y) +
    WalkLocal.betaPiFor' dat[P.config t W, RetainedUnit.isoForm P t W Jf, D]
      (PairConcrete.dirichletGaugeFunction S hG dat[P.config t W, RetainedUnit.isoForm P t W Jf, D])
      (RetainedUnit.isoForm P t W y) (RetainedUnit.isoForm P t W x) =
    WalkLocal.betaPiFor' dat[W, Jf, D] (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D]) x y +
      WalkLocal.betaPiFor' dat[W, Jf, D] (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D]) y x
  simp only [WalkLocal.betaPiFor', WalkLocal.gaugeDefectFor', LinearMap.compr₂_apply, LinearMap.add_apply,
    LinearMap.compl₁₂_apply, LinearMap.id_apply, LinearMap.flip_apply]
  rw [P.gaugeFunction_config hG S hd W hs D hD Jf _ x, P.gaugeFunction_config hG S hd W hs D hD Jf _ y,
    ← map_add ((ConcretePairing.pairForm1 (PairConcrete.aC S)).flip (RetainedUnit.isoForm P t W Jf)),
    ← map_add ((ConcretePairing.pairForm1 (PairConcrete.aC S)).flip Jf)]
  have e3 := P.defect3s_config (PairConcrete.aC S) (PairConcrete.aC_ne S) t W
    (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D] x) (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D] y)
  have key : PairConcrete.defect1 (P.config t W) (P.iso0 t (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D] x))
        (RetainedUnit.isoForm P t W y) +
      PairConcrete.defect3 (PairConcrete.aC S) (P.config t W)
        (P.iso0 t (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D] x))
        (P.iso0 t (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D] y)) +
      (PairConcrete.defect1 (P.config t W) (P.iso0 t (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D] y))
        (RetainedUnit.isoForm P t W x) +
      PairConcrete.defect3 (PairConcrete.aC S) (P.config t W)
        (P.iso0 t (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D] y))
        (P.iso0 t (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D] x))) =
      RetainedUnit.isoForm P t W (PairConcrete.defect1 W (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D] x) y +
        PairConcrete.defect3 (PairConcrete.aC S) W (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D] x)
          (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D] y) +
        (PairConcrete.defect1 W (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D] y) x +
        PairConcrete.defect3 (PairConcrete.aC S) W (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D] y)
          (PairConcrete.dirichletGaugeFunction S hG dat[W, Jf, D] x))) := by
    rw [P.defect1_config, P.defect1_config]
    rw [show ∀ a b c d : Form1 N (SequenceAverages.N0 S), a + b + (c + d) = a + c + (b + d) from
      fun a b c d => by abel, e3]
    simp only [← P.isoFormL_apply, ← map_add]
    congr 1
    abel
  have hflip : ∀ X Y : Form1 N (SequenceAverages.N0 S),
      (ConcretePairing.pairForm1 (PairConcrete.aC S)).flip Y X = ConcretePairing.pairForm1 (PairConcrete.aC S) X Y :=
    fun X Y => rfl
  rw [key, hflip, hflip, P.pairForm1_isoForm]

/-- **`G_π = (Δ_{𝖺,D} - Δ_π)^{-1}` on the compressed forms is transported**. -/
theorem Gpi_config [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {J : ℕ}
    {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t) (W : Config N (SequenceAverages.N0 S))
    (hs : P.SeqIso S hd W) (hW : ∀ μ x, W μ x ∈ G.complexified) (D : Set (Site (SequenceAverages.N0 S)))
    (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D) (Jf : Form1 N (SequenceAverages.N0 S)) (B : Form1 N (SequenceAverages.N0 S)) :
    PairConcrete.dirichletGpi S hG dat[P.config t W, RetainedUnit.isoForm P t W Jf, D] (RetainedUnit.isoForm P t W B) =
      RetainedUnit.isoForm P t W (PairConcrete.dirichletGpi S hG dat[W, Jf, D] B) := by
  have hW' : ∀ μ x, (W μ x)⁻¹ ∈ G.complexified := fun μ x => inv_mem (hW μ x)
  have hP : SequenceOperators.piF1 hG D * SequenceOperators.piF1 hG D = SequenceOperators.piF1 (N := N) hG D :=
    LinearMap.ext fun A => SequenceOperators.piF1_idem hG D A
  let E : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) := (P.isoFormL t W).toLinearMap
  let Ei : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) := (P.isoFormCLE t W).symm.toLinearEquiv.toLinearMap
  have h1 : E * Ei = 1 := LinearMap.ext fun A => (P.isoFormCLE t W).apply_symm_apply A
  have h2 : Ei * E = 1 := LinearMap.ext fun A => (P.isoFormCLE t W).symm_apply_apply A
  have hPA : SequenceOperators.piF1 hG D * E = E * SequenceOperators.piF1 hG D :=
    LinearMap.ext fun A => P.piF1_isoForm hG t W hW' D hD A
  set T' := SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) 1 D (PairConcrete.aC_ne S) -
    PairConcrete.dirichletDeltaPi S hG dat[P.config t W, RetainedUnit.isoForm P t W Jf, D] with hT'
  set T := SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) W 1 D (PairConcrete.aC_ne S) -
    PairConcrete.dirichletDeltaPi S hG dat[W, Jf, D] with hTdef
  have hT : (SequenceOperators.piF1 hG D * T' * SequenceOperators.piF1 hG D) * E =
      E * (SequenceOperators.piF1 hG D * T * SequenceOperators.piF1 hG D) := by
    refine LinearMap.ext fun A => ?_
    show SequenceOperators.piF1 hG D (T' (SequenceOperators.piF1 hG D (RetainedUnit.isoForm P t W A))) =
      RetainedUnit.isoForm P t W (SequenceOperators.piF1 hG D (T (SequenceOperators.piF1 hG D A)))
    rw [P.piF1_isoForm hG t W hW' D hD, hT', hTdef, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, map_sub,
      P.DeltaAD_compress_config hG S hd W hs hW 1 D hD (PairConcrete.aC_ne S) _ (piF1_mem hG D A),
      P.DeltaPi_config hG S hd W hs D hD Jf, P.piF1_isoForm hG t W hW' D hD, ← P.isoFormL_apply,
      ← P.isoFormL_apply, ← map_sub]
    rfl
  show CompressedInverse.cinv (SequenceOperators.piF1 hG D) T' (RetainedUnit.isoForm P t W B) =
    RetainedUnit.isoForm P t W (CompressedInverse.cinv (SequenceOperators.piF1 hG D) T B)
  rw [cinv_compress _ T' hP, cinv_compress _ T hP]
  exact SFCov.cinv_conj (SequenceOperators.piF1 hG D) (SequenceOperators.piF1 hG D * T * SequenceOperators.piF1 hG D)
    (SequenceOperators.piF1 hG D * T' * SequenceOperators.piF1 hG D) E Ei h1 h2 hPA hT B

/-! ### L5: the retained bonds of the layers and the transports of their functions -/

local notation "EN" => EuclideanSpace ℂ (Fin N × Fin N)

lemma bend_eq_step (S : SeqDom) (j : ℕ) (y : Tor (ellT S.L S.mT)) (μ : Fin 4) : S.bend j y μ = y + step S j μ := by
  funext ν
  simp only [SeqDom.bend, step, Pi.add_apply, Pi.single_apply]

/-- **The retained bonds of the layers (both ends in `Ω_D`) are preserved** when `Ω_D` is (`bondsOf_iso` at the level
of the bond). -/
lemma lbEquiv_retained (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hΩD : ∀ z, z ∈ ΩD ↔ P.applyT z + S.ef t ∈ ΩD) (c : LBond S) :
    P.lbEquiv S hd c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD ↔ c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD := by
  have hj : c.1.1 ≤ J := hd.lev _ c.2
  have hjk : c.1.1 ≤ S.k := hj.trans hd.le_k
  have hy : c.1.2.1 ∈ S.TL c.1.1 := c.2.2.1
  let D : Set (Site (nn (hS S) S.mT S.k c.1.1)) := {x | levelPoint S c.1.1 x ∈ ΩD}
  have hD : ∀ x, x ∈ D ↔ P.apply x + levelTrans S c.1.1 t ∈ D := fun x => by
    show levelPoint S c.1.1 x ∈ ΩD ↔ levelPoint S c.1.1 (P.apply x + levelTrans S c.1.1 t) ∈ ΩD
    rw [P.levelPoint_iso S hj hd.le_k t hd.mem]
    exact hΩD _
  have key := P.bondsOf_iso (levelTrans S c.1.1 t) D hD (c.1.2.2, crd S c.1.1 c.1.2.1)
  have hyx : c.1.2.1 = levelPoint S c.1.1 (crd S c.1.1 c.1.2.1) := (levelPoint_crd S hjk hy).symm
  show (levelPoint S c.1.1 (P.bondImg (levelTrans S c.1.1 t) (c.1.2.2, crd S c.1.1 c.1.2.1)).2 ∈ ΩD ∧
      S.bend c.1.1 (levelPoint S c.1.1 (P.bondImg (levelTrans S c.1.1 t) (c.1.2.2, crd S c.1.1 c.1.2.1)).2)
        (P.bondImg (levelTrans S c.1.1 t) (c.1.2.2, crd S c.1.1 c.1.2.1)).1 ∈ ΩD) ↔
    (c.1.2.1 ∈ ΩD ∧ S.bend c.1.1 c.1.2.1 c.1.2.2 ∈ ΩD)
  rw [bend_eq_step, bend_eq_step, ← RetainedInteriorStraddling.levelPoint_step S hjk]
  conv_rhs => rw [hyx, ← RetainedInteriorStraddling.levelPoint_step S hjk]
  exact key

/-- The retained bonds of the layers permuted. -/
def rEquiv (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hΩD : ∀ z, z ∈ ΩD ↔ P.applyT z + S.ef t ∈ ΩD) :
    BlockFormDirichlet.retainedLayerBonds S ΩD ≃ BlockFormDirichlet.retainedLayerBonds S ΩD :=
  Equiv.subtypeEquiv (P.lbEquiv S hd) fun c => (P.lbEquiv_retained S hd ΩD hΩD c).symm

/-- The averaged configuration at a bond of the layers: `Mʲ(W)(c)`. -/
def mLB (S : SeqDom) (W : Config N (SequenceAverages.N0 S)) (c : LBond S) : GLN :=
  (Mpow (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) W c.1.1) c.1.2.2 (crd S c.1.1 c.1.2.1)

/-- The coefficient of the transport at the image of `c`: `-Ad_{Mʲ(W)(c)⁻¹}` for a reflected direction, else `id`. -/
def coefM (S : SeqDom) (W : Config N (SequenceAverages.N0 S)) (c : LBond S) (X : Mat) : Mat :=
  if P.neg c.1.2.2 then -Ad (mLB S W c)⁻¹ X else X

lemma lbVal_eq (S : SeqDom) (W : Config N (SequenceAverages.N0 S)) (ν : LBond S → Mat) (c : LBond S) :
    P.lbVal S W ν c = P.coefM S W c (ν c) := rfl

lemma coefM_zero (S : SeqDom) (W : Config N (SequenceAverages.N0 S)) (c : LBond S) : P.coefM S W c 0 = 0 := by
  unfold coefM; split_ifs <;> simp [Ad]

lemma coefM_smul (S : SeqDom) (W : Config N (SequenceAverages.N0 S)) (c : LBond S) (s : ℂ) (X : Mat) :
    P.coefM S W c (s • X) = s • P.coefM S W c X := by
  unfold coefM; split_ifs <;> simp [Ad_smul]

lemma proj_coefM [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (W : Config N (SequenceAverages.N0 S))
    (hM : ∀ c, mLB S W c ∈ G.complexified) (c : LBond S) (X : Mat) :
    piProj hG (P.coefM S W c X) = P.coefM S W c (piProj hG X) := by
  unfold coefM
  split_ifs
  · rw [proj_neg' hG, proj_Ad hG (inv_mem (hM c))]
  · rfl

/-- **The transport of the functions on the retained bonds**. -/
def isoR (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hΩD : ∀ z, z ∈ ΩD ↔ P.applyT z + S.ef t ∈ ΩD)
    (W : Config N (SequenceAverages.N0 S)) (ν : BlockFormDirichlet.retainedLayerBonds S ΩD → Mat) :
    BlockFormDirichlet.retainedLayerBonds S ΩD → Mat := fun c' =>
  P.coefM S W ((P.rEquiv S hd ΩD hΩD).symm c').val (ν ((P.rEquiv S hd ΩD hΩD).symm c'))

lemma isoR_img (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hΩD : ∀ z, z ∈ ΩD ↔ P.applyT z + S.ef t ∈ ΩD)
    (W : Config N (SequenceAverages.N0 S)) (ν : BlockFormDirichlet.retainedLayerBonds S ΩD → Mat)
    (c : BlockFormDirichlet.retainedLayerBonds S ΩD) :
    P.isoR S hd ΩD hΩD W ν (P.rEquiv S hd ΩD hΩD c) = P.coefM S W c.val (ν c) := by
  simp only [isoR, Equiv.symm_apply_apply]

/-- The extension by zero commutes with the transports. -/
lemma extend_isoR (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hΩD : ∀ z, z ∈ ΩD ↔ P.applyT z + S.ef t ∈ ΩD)
    (W : Config N (SequenceAverages.N0 S)) (ν : BlockFormDirichlet.retainedLayerBonds S ΩD → Mat) :
    BlockFormDirichlet.extendLayerData S (P.isoR S hd ΩD hΩD W ν) =
      P.isoLB S hd W (BlockFormDirichlet.extendLayerData S ν) := by
  classical
  funext c'
  obtain ⟨c, rfl⟩ := (P.lbEquiv S hd).surjective c'
  rw [P.isoLB_img, P.lbVal_eq]
  simp only [BlockFormDirichlet.extendLayerData]
  by_cases hc : c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD
  · have hc' : P.lbEquiv S hd c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD :=
      (P.lbEquiv_retained S hd ΩD hΩD c).2 hc
    rw [dif_pos hc', dif_pos hc]
    have e : (⟨P.lbEquiv S hd c, hc'⟩ : BlockFormDirichlet.retainedLayerBonds S ΩD) =
        P.rEquiv S hd ΩD hΩD ⟨c, hc⟩ := rfl
    rw [e, P.isoR_img]
  · rw [dif_neg (fun h => hc ((P.lbEquiv_retained S hd ΩD hΩD c).1 h)), dif_neg hc, P.coefM_zero]

/-- The restriction to the retained bonds commutes with the transports. -/
lemma restrict_isoLB (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hΩD : ∀ z, z ∈ ΩD ↔ P.applyT z + S.ef t ∈ ΩD)
    (W : Config N (SequenceAverages.N0 S)) (η : LBond S → Mat) :
    (fun p : BlockFormDirichlet.retainedLayerBonds S ΩD => P.isoLB S hd W η p.val) =
      P.isoR S hd ΩD hΩD W (fun p : BlockFormDirichlet.retainedLayerBonds S ΩD => η p.val) := by
  funext p'
  obtain ⟨p, rfl⟩ := (P.rEquiv S hd ΩD hΩD).surjective p'
  rw [P.isoR_img]
  show P.isoLB S hd W η (P.lbEquiv S hd p.val) = _
  rw [P.isoLB_img, P.lbVal_eq]

/-- `-Ad_g` or `id` on `𝔤^c`. -/
def negAdOrId [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (b : Bool) (g : GLN) (hg : g ∈ G.complexified) :
    lieCE hG →ₗ[ℂ] lieCE hG :=
  if b then -WalkLocal.adLie hG g hg else LinearMap.id

/-- The coefficient on `𝔤^c ⊂ ℂ^{N×N}`. -/
def coefL [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (W : Config N (SequenceAverages.N0 S))
    (hM : ∀ c, mLB S W c ∈ G.complexified) (c : LBond S) : lieCE hG →ₗ[ℂ] lieCE hG :=
  negAdOrId hG (P.neg c.1.2.2) (mLB S W c)⁻¹ (inv_mem (hM c))

/-- Its inverse. -/
def coefLi [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (W : Config N (SequenceAverages.N0 S))
    (hM : ∀ c, mLB S W c ∈ G.complexified) (c : LBond S) : lieCE hG →ₗ[ℂ] lieCE hG :=
  negAdOrId hG (P.neg c.1.2.2) (mLB S W c) (hM c)

lemma coefL_val [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (W : Config N (SequenceAverages.N0 S))
    (hM : ∀ c, mLB S W c ∈ G.complexified) (c : LBond S) (Z : lieCE hG) :
    ((P.coefL hG S W hM c Z : lieCE hG) : EN) = flat (P.coefM S W c (flat.symm (Z : EN))) := by
  unfold coefL coefM negAdOrId
  split_ifs
  · simp only [LinearMap.neg_apply, Submodule.coe_neg, WalkLocal.adLie_val, map_neg]
  · simp only [LinearMap.id_apply, LinearEquiv.apply_symm_apply]

lemma Ad_inv_Ad' (g : GLN) (X : Mat) : Ad g (Ad g⁻¹ X) = X := by
  rw [← Ad_mul, mul_inv_cancel, Ad_one]

lemma coefLi_coefL [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (W : Config N (SequenceAverages.N0 S))
    (hM : ∀ c, mLB S W c ∈ G.complexified) (c : LBond S) (Z : lieCE hG) : P.coefLi hG S W hM c (P.coefL hG S W hM c Z) = Z := by
  unfold coefL coefLi negAdOrId
  split_ifs
  · apply Subtype.ext
    simp only [LinearMap.neg_apply, map_neg, neg_neg, Submodule.coe_neg, WalkLocal.adLie_val,
      LinearEquiv.symm_apply_apply, Ad_neg, Ad_inv_Ad', LinearEquiv.apply_symm_apply]
  · rfl

lemma coefL_coefLi [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (W : Config N (SequenceAverages.N0 S))
    (hM : ∀ c, mLB S W c ∈ G.complexified) (c : LBond S) (Z : lieCE hG) : P.coefL hG S W hM c (P.coefLi hG S W hM c Z) = Z := by
  unfold coefL coefLi negAdOrId
  split_ifs
  · apply Subtype.ext
    simp only [LinearMap.neg_apply, map_neg, neg_neg, Submodule.coe_neg, WalkLocal.adLie_val,
      LinearEquiv.symm_apply_apply, Ad_neg, Ad_inv_Ad, LinearEquiv.apply_symm_apply]
  · rfl

/-! ### L5: the layer kernel and its inverse, `H_π`, `H_π^TJ` -/

section LayerIso

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)}
  (hd : P.IsoData S J t) (ΩD : Set (Tor (ellT S.L S.mT))) (hΩD : ∀ z, z ∈ ΩD ↔ P.applyT z + S.ef t ∈ ΩD)
  (W : Config N (SequenceAverages.N0 S)) (hM : ∀ c, mLB S W c ∈ G.complexified)

local notation "R" => BlockFormDirichlet.retainedLayerBonds S ΩD

/-- **The transport of the scaled data on the retained bonds**, in `L²(retained bonds; 𝔤^c)`. -/
def isoL2 : Module.End ℂ (L2 R (lieCE hG)) :=
  (WithLp.linearEquiv 2 ℂ (R → lieCE hG)).symm.toLinearMap ∘ₗ
    (LinearMap.pi fun c' => P.coefL hG S W hM ((P.rEquiv S hd ΩD hΩD).symm c').val ∘ₗ
      LinearMap.proj ((P.rEquiv S hd ΩD hΩD).symm c')) ∘ₗ
    (WithLp.linearEquiv 2 ℂ (R → lieCE hG)).toLinearMap

/-- Its inverse. -/
def isoL2i : Module.End ℂ (L2 R (lieCE hG)) :=
  (WithLp.linearEquiv 2 ℂ (R → lieCE hG)).symm.toLinearMap ∘ₗ
    (LinearMap.pi fun c => P.coefLi hG S W hM c.val ∘ₗ LinearMap.proj (P.rEquiv S hd ΩD hΩD c)) ∘ₗ
    (WithLp.linearEquiv 2 ℂ (R → lieCE hG)).toLinearMap

lemma isoL2_img (μ : L2 R (lieCE hG)) (c : R) :
    (P.isoL2 hG S hd ΩD hΩD W hM μ).ofLp (P.rEquiv S hd ΩD hΩD c) = P.coefL hG S W hM c.val (μ.ofLp c) := by
  show P.coefL hG S W hM ((P.rEquiv S hd ΩD hΩD).symm (P.rEquiv S hd ΩD hΩD c)).val
    (μ.ofLp ((P.rEquiv S hd ΩD hΩD).symm (P.rEquiv S hd ΩD hΩD c))) = _
  rw [Equiv.symm_apply_apply]

lemma isoL2i_mul : P.isoL2i hG S hd ΩD hΩD W hM * P.isoL2 hG S hd ΩD hΩD W hM = 1 := by
  refine LinearMap.ext fun μ => PiLp.ext fun c => ?_
  show P.coefLi hG S W hM c.val ((P.isoL2 hG S hd ΩD hΩD W hM μ).ofLp (P.rEquiv S hd ΩD hΩD c)) = μ.ofLp c
  rw [P.isoL2_img, P.coefLi_coefL]

lemma isoL2_mul_inv : P.isoL2 hG S hd ΩD hΩD W hM * P.isoL2i hG S hd ΩD hΩD W hM = 1 := by
  refine LinearMap.ext fun μ => PiLp.ext fun c' => ?_
  obtain ⟨c, rfl⟩ := (P.rEquiv S hd ΩD hΩD).surjective c'
  show (P.isoL2 hG S hd ΩD hΩD W hM (P.isoL2i hG S hd ΩD hΩD W hM μ)).ofLp (P.rEquiv S hd ΩD hΩD c) = _
  rw [P.isoL2_img]
  exact P.coefL_coefLi hG S W hM c.val _

/-- The scaling of the data commutes with the transports (`proj_coefM`: `Mʲ(W)` has values in `G^c`). -/
lemma scale_isoR (ν : R → Mat) :
    WalkLocal.retainedLayerScale hG (P.isoR S hd ΩD hΩD W ν) =
      P.isoL2 hG S hd ΩD hΩD W hM (WalkLocal.retainedLayerScale hG ν) := by
  refine PiLp.ext fun c' => Subtype.ext ?_
  obtain ⟨c, rfl⟩ := (P.rEquiv S hd ΩD hΩD).surjective c'
  rw [P.isoL2_img, P.coefL_val]
  change flat (piProj hG ((((P.rEquiv S hd ΩD hΩD c).val.ac : ℝ) : ℂ) •
      P.isoR S hd ΩD hΩD W ν (P.rEquiv S hd ΩD hΩD c))) =
    flat (P.coefM S W c.val (flat.symm (flat (piProj hG (((c.val.ac : ℝ) : ℂ) • ν c)))))
  rw [P.isoR_img, LinearEquiv.symm_apply_apply, ← P.coefM_smul, P.proj_coefM hG S W hM]
  rfl

/-- The unscaling of the data commutes with the transports. -/
lemma unscale_isoL2 (μ : L2 R (lieCE hG)) :
    WalkLocal.retainedLayerUnscale hG (P.isoL2 hG S hd ΩD hΩD W hM μ) =
      P.isoR S hd ΩD hΩD W (WalkLocal.retainedLayerUnscale hG μ) := by
  funext c'
  obtain ⟨c, rfl⟩ := (P.rEquiv S hd ΩD hΩD).surjective c'
  rw [P.isoR_img]
  show ((((P.rEquiv S hd ΩD hΩD c).val.ac ^ 3)⁻¹ : ℝ) : ℂ) •
      flat.symm ((P.isoL2 hG S hd ΩD hΩD W hM μ).ofLp (P.rEquiv S hd ΩD hΩD c) : EN) =
    P.coefM S W c.val ((((c.val.ac ^ 3)⁻¹ : ℝ) : ℂ) • flat.symm (μ.ofLp c : EN))
  rw [P.isoL2_img, P.coefL_val, LinearEquiv.symm_apply_apply, P.coefM_smul]
  rfl

/-- **The layer kernel is conjugated by the transports**: `K'·isoL2 = isoL2·K` when `F' T = T F`
(`retainedLayerGreenKernel_apply`, `Qseq_config`, `QseqStar_config`). -/
theorem kerLin_layer_config (hs : P.SeqIso S hd W) (F F' : Module.End ℂ (Form1 N (SequenceAverages.N0 S)))
    (hF : ∀ A, F' (RetainedUnit.isoForm P t W A) = RetainedUnit.isoForm P t W (F A)) :
    kerLin (ι := R) (V := lieCE hG) (WalkLocal.retainedLayerGreenKernel hG (ΩD := ΩD) (P.config t W) F') *
        P.isoL2 hG S hd ΩD hΩD W hM =
      P.isoL2 hG S hd ΩD hΩD W hM *
        kerLin (ι := R) (V := lieCE hG) (WalkLocal.retainedLayerGreenKernel hG (ΩD := ΩD) W F) := by
  refine LinearMap.ext fun μ => PiLp.ext fun c' => Subtype.ext ?_
  obtain ⟨c, rfl⟩ := (P.rEquiv S hd ΩD hΩD).surjective c'
  change ((kerApply (WalkLocal.retainedLayerGreenKernel hG (ΩD := ΩD) (P.config t W) F')
      (P.isoL2 hG S hd ΩD hΩD W hM μ)).ofLp (P.rEquiv S hd ΩD hΩD c) : EN) =
    ((P.isoL2 hG S hd ΩD hΩD W hM (kerApply (WalkLocal.retainedLayerGreenKernel hG (ΩD := ΩD) W F) μ)).ofLp
      (P.rEquiv S hd ΩD hΩD c) : EN)
  rw [P.isoL2_img, P.coefL_val, WalkLocal.retainedLayerGreenKernel_apply, WalkLocal.retainedLayerGreenKernel_apply,
    P.unscale_isoL2, P.extend_isoR, P.QseqStar_config S hd W hs, hF, P.Qseq_config_cone S hd W hs,
    show (P.rEquiv S hd ΩD hΩD c).val = P.lbEquiv S hd c.val from rfl, P.isoLB_img, P.lbVal_eq]
  change flat (piProj hG (_ • P.coefM S W c.val _)) = flat (P.coefM S W c.val (flat.symm (flat (piProj hG (_ • _)))))
  rw [LinearEquiv.symm_apply_apply, ← P.coefM_smul, P.proj_coefM hG S W hM]
  rfl

include hΩD hM in
/-- **The layer solve is transported**. -/
theorem layerGreenSolve_config (hs : P.SeqIso S hd W) (F F' : Module.End ℂ (Form1 N (SequenceAverages.N0 S)))
    (hF : ∀ A, F' (RetainedUnit.isoForm P t W A) = RetainedUnit.isoForm P t W (F A)) (ν : R → Mat) :
    WalkLocal.retainedLayerGreenSolve hG (ΩD := ΩD) (P.config t W) F' (P.isoR S hd ΩD hΩD W ν) =
      P.isoR S hd ΩD hΩD W (WalkLocal.retainedLayerGreenSolve hG (ΩD := ΩD) W F ν) := by
  set T := P.isoL2 hG S hd ΩD hΩD W hM
  set T' := P.isoL2i hG S hd ΩD hΩD W hM
  set KL := kerLin (ι := R) (V := lieCE hG) (WalkLocal.retainedLayerGreenKernel hG (ΩD := ΩD) W F)
  set K'L := kerLin (ι := R) (V := lieCE hG) (WalkLocal.retainedLayerGreenKernel hG (ΩD := ΩD) (P.config t W) F')
  have h1 : T' * T = 1 := P.isoL2i_mul hG S hd ΩD hΩD W hM
  have h2 : T * T' = 1 := P.isoL2_mul_inv hG S hd ΩD hΩD W hM
  have hK : K'L * T = T * KL := P.kerLin_layer_config hG S hd ΩD hΩD W hM hs F F' hF
  have hK' : K'L = T * KL * T' := by rw [← hK, mul_assoc, h2, mul_one]
  have hinv : Ring.inverse K'L = T * Ring.inverse KL * T' := by
    rw [hK']; exact WalkLocal.ring_inverse_conj T T' KL h1 h2
  show WalkLocal.retainedLayerUnscale hG (Ring.inverse K'L (WalkLocal.retainedLayerScale hG (P.isoR S hd ΩD hΩD W ν))) =
    P.isoR S hd ΩD hΩD W (WalkLocal.retainedLayerUnscale hG (Ring.inverse KL (WalkLocal.retainedLayerScale hG ν)))
  rw [hinv, P.scale_isoR hG S hd ΩD hΩD W hM]
  rw [show (T * Ring.inverse KL * T') (T (WalkLocal.retainedLayerScale hG ν)) =
      T (Ring.inverse KL ((T' * T) (WalkLocal.retainedLayerScale hG ν))) from rfl, h1]
  exact P.unscale_isoL2 hG S hd ΩD hΩD W hM _

include hΩD hM in
/-- **The layer inverse is transported**: `(Q_{rW}F'Q^*_{rW})^{-1}_{layer}(ν') = ((QFQ^*)^{-1}_{layer}ν)'`. -/
theorem layerInverse_config (hs : P.SeqIso S hd W) (F F' : Module.End ℂ (Form1 N (SequenceAverages.N0 S)))
    (hF : ∀ A, F' (RetainedUnit.isoForm P t W A) = RetainedUnit.isoForm P t W (F A)) (ν : LBond S → Mat) :
    WalkLocal.retainedLayerInverseL hG ΩD (P.config t W) F' (P.isoLB S hd W ν) =
      P.isoLB S hd W (WalkLocal.retainedLayerInverseL hG ΩD W F ν) := by
  have e1 : ∀ (U : Config N (SequenceAverages.N0 S)) (F₀ : Module.End ℂ (Form1 N (SequenceAverages.N0 S)))
      (η : LBond S → Mat), WalkLocal.retainedLayerInverseL hG ΩD U F₀ η =
        BlockFormDirichlet.extendLayerData S (WalkLocal.retainedLayerGreenSolve hG U F₀ (fun p : R => η p.val)) :=
    fun U F₀ η => funext fun c => WalkLocal.retainedLayerInverseL_apply hG ΩD U F₀ η c
  rw [e1, e1, P.restrict_isoLB S hd ΩD hΩD W, P.layerGreenSolve_config hG S hd ΩD hΩD W hM hs F F' hF,
    P.extend_isoR]

include hΩD hM in
/-- **The response `FQ^*(QFQ^*)^{-1}_{layer}` is transported**. -/
theorem layerResponse_config (hs : P.SeqIso S hd W) (F F' : Module.End ℂ (Form1 N (SequenceAverages.N0 S)))
    (hF : ∀ A, F' (RetainedUnit.isoForm P t W A) = RetainedUnit.isoForm P t W (F A)) (ν : LBond S → Mat) :
    F' (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W)
        (WalkLocal.retainedLayerInverseL hG ΩD (P.config t W) F' (P.isoLB S hd W ν))) =
      RetainedUnit.isoForm P t W (F (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) W
        (WalkLocal.retainedLayerInverseL hG ΩD W F ν))) := by
  rw [P.layerInverse_config hG S hd ΩD hΩD W hM hs F F' hF, P.QseqStar_config S hd W hs, hF]

include hΩD in
/-- The site domain of `Ω_D` is preserved. -/
lemma efD_iso : ∀ x, x ∈ S.ef ⁻¹' ΩD ↔ P.apply x + t ∈ S.ef ⁻¹' ΩD := fun x => by
  show S.ef x ∈ ΩD ↔ S.ef (P.apply x + t) ∈ ΩD
  rw [P.ef_iso]
  exact hΩD _

include hΩD hM in
/-- **`H_π = G_πQ^*(QG_πQ^*)^{-1}_{layer}` is transported** at `(rW, J')`. -/
theorem Hpi_config (hs : P.SeqIso S hd W) (hW : ∀ μ x, W μ x ∈ G.complexified) (Jf : Form1 N (SequenceAverages.N0 S))
    (ν : LBond S → Mat) :
    WalkLocal.dirichletHpi hG ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf) (P.isoLB S hd W ν) =
      RetainedUnit.isoForm P t W (WalkLocal.dirichletHpi hG ΩD W Jf ν) :=
  P.layerResponse_config hG S hd ΩD hΩD W hM hs _ _
    (fun A => P.Gpi_config hG S hd W hs hW (S.ef ⁻¹' ΩD) (P.efD_iso S ΩD hΩD) Jf A) ν

/-- The transport of the functions on the bonds of the layers is onto. -/
lemma isoLB_surjective (ν' : LBond S → Mat) : ∃ ν, P.isoLB S hd W ν = ν' := by
  refine ⟨fun c => if P.neg c.1.2.2 then -Ad (mLB S W c) (ν' (P.lbEquiv S hd c)) else ν' (P.lbEquiv S hd c), ?_⟩
  funext c'
  obtain ⟨c, rfl⟩ := (P.lbEquiv S hd).surjective c'
  rw [P.isoLB_img, P.lbVal_eq]
  unfold coefM
  split_ifs
  · rw [Ad_neg, neg_neg, Ad_inv_Ad]
  · rfl

include hΩD hM in
/-- **The transposed current `H_π^TJ` is transported** (`transpose_spec`, `Hpi_config`, both pairings invariant). -/
theorem HpiTC_config (hs : P.SeqIso S hd W) (hW : ∀ μ x, W μ x ∈ G.complexified)
    (Jf : Form1 N (SequenceAverages.N0 S)) :
    WalkLocal.dirichletHpiTransposeCurrent hG ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf) =
      P.isoLB S hd W (WalkLocal.dirichletHpiTransposeCurrent hG ΩD W Jf) := by
  rw [← sub_eq_zero]
  refine (pairLB_nondegenerate S N).1 _ fun ν' => ?_
  obtain ⟨ν, rfl⟩ := P.isoLB_surjective S hd W ν'
  rw [LinearMap.map_sub₂]
  simp only [WalkLocal.dirichletHpiTransposeCurrent]
  rw [ConcretePairing.transpose_spec, P.Hpi_config hG S hd ΩD hΩD W hM hs hW, P.pairForm1_isoForm, P.pairLB_isoLB,
    ConcretePairing.transpose_spec, sub_self]

/-! ### L5: `𝖢^{(2)}`, `Δ^{(2)}`, `Δ^{(2)}_π`, `G₁`, `H₁` -/

/-- The coefficient of the transport at the image of `c` as a continuous linear isomorphism. -/
def coefE (c : LBond S) : Mat ≃L[ℂ] Mat :=
  if P.neg c.1.2.2 then negAdEquiv (mLB S W c)⁻¹ else ContinuousLinearEquiv.refl ℂ Mat

lemma coefE_apply (c : LBond S) (X : Mat) : P.coefE S W c X = P.coefM S W c X := by
  unfold coefE coefM
  split_ifs <;> rfl

/-- **The conditions of the transport of `B^{(j)}` near `0`**: a closed family of bonds of the levels containing the
bonds of the layers, at whose boxes `(1/i)log𝓜` is analytic at `W` and `BondIso` holds, and `ConeM` at the images of the
bonds of the boxes. -/
structure BseqIso (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (_hd : P.IsoData S J t)
    (W : Config N (SequenceAverages.N0 S)) where
  Fam : ∀ l, Set (Fin 4 × Site (nn (hS S) S.mT S.k l))
  closed : LocalLevels.ConeClosed (hS S) S.mT S.k Fam J
  layers : LocalLevels.HasLayers S Fam
  an : ∀ l < J, ∀ κ z, (κ, z) ∈ Fam (l + 1) →
    LocalLevels.AnAt (Mpow (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) W l) (up (hS S) S.mT S.k l z) κ
      (hS S)
  bond : ∀ l < J, ∀ κ z, (κ, z) ∈ Fam (l + 1) →
    P.BondIso (levelTrans S l t) (Mpow (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) W l)
      (up (hS S) S.mT S.k l z) κ (hS S)
  coneM : ∀ l < J, ∀ κ z, (κ, z) ∈ Fam (l + 1) → ∀ b : Fin 4 × Site (nn (hS S) S.mT S.k l),
    RelativeAverage.BoxBond (up (hS S) S.mT S.k l z) (hS S) κ b.1 b.2 →
      P.ConeM (hS S) S.mT S.k W (fun j => levelTrans S j t) l (P.bondImg (levelTrans S l t) b).1
        (P.bondImg (levelTrans S l t) b).2

/-- **`𝖢^{(2)}` is transported**: `𝖢^{(2)}(rW)(A'₁, A'₂) = (𝖢^{(2)}(W)(A₁, A₂))'` at the bonds of the layers
(`Bseq_config_eventually` along `A ↦ a₀A`, `fderiv2_of_eventuallyEq`). -/
theorem C2_config (hs : P.SeqIso S hd W) (hB : P.BseqIso S hd W) (A₁ A₂ : Form1 N (SequenceAverages.N0 S)) :
    PairConcrete.C2 S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W) (RetainedUnit.isoForm P t W A₁)
        (RetainedUnit.isoForm P t W A₂) =
      P.isoLB S hd W (PairConcrete.C2 S (fun _ => True) (fun W => LogM (W : Mat)) W A₁ A₂) := by
  have h0 := levelTrans_zero S t
  have ht' : ∀ j < J, up (hS S) S.mT S.k j (levelTrans S (j + 1) t) = levelTrans S j t :=
    fun j hj => up_levelTrans S hj hd.le_k t hd.mem
  funext c'
  obtain ⟨c, rfl⟩ := (P.lbEquiv S hd).surjective c'
  rw [P.isoLB_img, P.lbVal_eq]
  have hj : c.1.1 ≤ J := hd.lev _ c.2
  have hjk : c.1.1 ≤ S.k := hj.trans hd.le_k
  have hBs := P.Bseq_config_eventually (hS S) S.mT S.k hs.dims J hd.le_k (fun j => levelTrans S j t) ht' W hB.Fam
    hB.closed hB.an hB.bond hB.coneM c.1.1 hj c.1.2.2 (crd S c.1.1 c.1.2.1) (hB.layers c)
  simp only [h0] at hBs
  have hs0 : Filter.Tendsto (fun A : Form1 N (SequenceAverages.N0 S) => PairConcrete.aC S • A) (nhds 0) (nhds 0) := by
    have := (continuous_const_smul (PairConcrete.aC S)).tendsto (0 : Form1 N (SequenceAverages.N0 S))
    rwa [smul_zero] at this
  have hev : (fun A => PairConcrete.remMap S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W)
      (P.lbEquiv S hd c) (P.isoFormCLE t W A)) =ᶠ[nhds 0]
      (fun A => P.coefE S W c (PairConcrete.remMap S (fun _ => True) (fun W => LogM (W : Mat)) W c A)) := by
    filter_upwards [hs0.eventually hBs] with A hA
    have e : PairConcrete.aC S • RetainedUnit.isoForm P t W A = RetainedUnit.isoForm P t W (PairConcrete.aC S • A) :=
      ((P.isoFormL t W).map_smul _ A).symm
    show PairConcrete.Bseq (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W)
        (PairConcrete.aC S • RetainedUnit.isoForm P t W A) c.1.1
        (P.bondImg (levelTrans S c.1.1 t) (c.1.2.2, crd S c.1.1 c.1.2.1)).1
        (crd S c.1.1 (levelPoint S c.1.1 (P.bondImg (levelTrans S c.1.1 t) (c.1.2.2, crd S c.1.1 c.1.2.1)).2)) = _
    rw [RetainedInteriorStraddling.levelCoordinates S hjk, e, hA, P.isoForm_at_bondImg, P.coefE_apply]
    rfl
  have h2 := fderiv2_of_eventuallyEq (P.isoFormCLE t W) (P.coefE S W c) hev A₁ A₂
  simp only [PairConcrete.C2, LinearMap.mk₂_apply]
  rw [show RetainedUnit.isoForm P t W A₁ = P.isoFormCLE t W A₁ from rfl,
    show RetainedUnit.isoForm P t W A₂ = P.isoFormCLE t W A₂ from rfl, h2, P.coefE_apply, ← P.coefM_smul]
  rfl

include hΩD hM in
/-- **`Δ^{(2)}` is transported** at `(rW, J')` (`symOp` of `2⟨H_π^TJ, 𝖢^{(2)}(A, B)⟩`; `C2_config`, `HpiTC_config`). -/
theorem Delta2_config (hs : P.SeqIso S hd W) (hB : P.BseqIso S hd W) (hW : ∀ μ x, W μ x ∈ G.complexified)
    (Jf : Form1 N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) :
    WalkLocal.dirichletDelta2 hG ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf) (RetainedUnit.isoForm P t W A) =
      RetainedUnit.isoForm P t W (WalkLocal.dirichletDelta2 hG ΩD W Jf A) := by
  have key : ∀ x y : Form1 N (SequenceAverages.N0 S),
      ((PairConcrete.C2 S (fun _ => True) (fun W => LogM (W : Mat)) (P.config t W)).compr₂
        ((2 : ℂ) • pairLB S N (WalkLocal.dirichletHpiTransposeCurrent hG ΩD (P.config t W)
          (RetainedUnit.isoForm P t W Jf)))) ((P.isoFormL t W).toLinearMap x) ((P.isoFormL t W).toLinearMap y) =
      ((PairConcrete.C2 S (fun _ => True) (fun W => LogM (W : Mat)) W).compr₂
        ((2 : ℂ) • pairLB S N (WalkLocal.dirichletHpiTransposeCurrent hG ΩD W Jf))) x y := by
    intro x y
    rw [show (P.isoFormL t W).toLinearMap x = RetainedUnit.isoForm P t W x from rfl,
      show (P.isoFormL t W).toLinearMap y = RetainedUnit.isoForm P t W y from rfl]
    simp only [LinearMap.compr₂_apply, LinearMap.smul_apply]
    rw [P.C2_config S hd W hs hB, P.HpiTC_config hG S hd ΩD hΩD W hM hs hW, P.pairLB_isoLB]
  unfold WalkLocal.dirichletDelta2
  exact symOp_conj_sym _ _ _ _ (P.isoFormL t W).toLinearMap (P.isoFormCLE t W).symm.toLinearEquiv.toLinearMap
    (fun x => (P.isoFormCLE t W).apply_symm_apply x) (fun x y => P.pairForm1_isoForm t W _ x y)
    (fun x y => by rw [key x y, key y x]) A

include hΩD hM in
/-- **`Δ^{(2)}_π = 𝒫^TΔ^{(2)}𝒫` is transported**. -/
theorem Delta2pi_config (hs : P.SeqIso S hd W) (hB : P.BseqIso S hd W) (hW : ∀ μ x, W μ x ∈ G.complexified)
    (Jf : Form1 N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) :
    WalkLocal.dirichletDelta2pi hG ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf) (RetainedUnit.isoForm P t W A) =
      RetainedUnit.isoForm P t W (WalkLocal.dirichletDelta2pi hG ΩD W Jf A) := by
  show WalkLocal.dirichletPcalT hG dat[P.config t W, RetainedUnit.isoForm P t W Jf, S.ef ⁻¹' ΩD]
      (WalkLocal.dirichletDelta2 hG ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf)
        (WalkLocal.dirichletPcal hG dat[P.config t W, RetainedUnit.isoForm P t W Jf, S.ef ⁻¹' ΩD]
          (RetainedUnit.isoForm P t W A))) =
    RetainedUnit.isoForm P t W (WalkLocal.dirichletPcalT hG dat[W, Jf, S.ef ⁻¹' ΩD]
      (WalkLocal.dirichletDelta2 hG ΩD W Jf (WalkLocal.dirichletPcal hG dat[W, Jf, S.ef ⁻¹' ΩD] A)))
  rw [P.Pcal_config hG S hd W hs (S.ef ⁻¹' ΩD) (P.efD_iso S ΩD hΩD) Jf, P.Delta2_config hG S hd ΩD hΩD W hM hs hB hW,
    P.PcalT_config hG S hd W hs (S.ef ⁻¹' ΩD) (P.efD_iso S ΩD hΩD) Jf]

/-- The operator `Δ_{𝖺,D} - Δ_π - Δ^{(2)}_π` applied to a form. -/
lemma G1Op_apply (V : Config N (SequenceAverages.N0 S)) (Jf A : Form1 N (SequenceAverages.N0 S)) :
    WalkLocal.dirichletG1Operator hG ΩD V Jf A =
      SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S) A -
        (PairConcrete.dirichletDeltaPi S hG dat[V, Jf, S.ef ⁻¹' ΩD] A +
          WalkLocal.dirichletDelta2pi hG ΩD V Jf A) := rfl

include hΩD hM in
/-- **`G₁ = (Δ_{𝖺,D} - Δ_π - Δ^{(2)}_π)^{-1}` on the compressed forms is transported**. -/
theorem G1_config (hs : P.SeqIso S hd W) (hB : P.BseqIso S hd W) (hW : ∀ μ x, W μ x ∈ G.complexified)
    (Jf : Form1 N (SequenceAverages.N0 S)) (B : Form1 N (SequenceAverages.N0 S)) :
    WalkLocal.dirichletG1 hG ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf) (RetainedUnit.isoForm P t W B) =
      RetainedUnit.isoForm P t W (WalkLocal.dirichletG1 hG ΩD W Jf B) := by
  have hW' : ∀ μ x, (W μ x)⁻¹ ∈ G.complexified := fun μ x => inv_mem (hW μ x)
  have hD := P.efD_iso S ΩD hΩD
  have hP : SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD) * SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD) =
      SequenceOperators.piF1 (N := N) hG (S.ef ⁻¹' ΩD) :=
    LinearMap.ext fun A => SequenceOperators.piF1_idem hG _ A
  let E : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) := (P.isoFormL t W).toLinearMap
  let Ei : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) := (P.isoFormCLE t W).symm.toLinearEquiv.toLinearMap
  have h1 : E * Ei = 1 := LinearMap.ext fun A => (P.isoFormCLE t W).apply_symm_apply A
  have h2 : Ei * E = 1 := LinearMap.ext fun A => (P.isoFormCLE t W).symm_apply_apply A
  have hPA : SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD) * E = E * SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD) :=
    LinearMap.ext fun A => P.piF1_isoForm hG t W hW' _ hD A
  have hTa : ∀ A, SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD) (WalkLocal.dirichletG1Operator hG ΩD (P.config t W)
      (RetainedUnit.isoForm P t W Jf) (SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD) (RetainedUnit.isoForm P t W A))) =
      RetainedUnit.isoForm P t W (SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD)
        (WalkLocal.dirichletG1Operator hG ΩD W Jf (SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD) A))) := by
    intro A
    rw [P.piF1_isoForm hG t W hW' _ hD, G1Op_apply, G1Op_apply,
      map_sub (SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD)), map_add (SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD)),
      P.DeltaAD_compress_config hG S hd W hs hW 1 _ hD (PairConcrete.aC_ne S) _ (piF1_mem hG _ A),
      P.DeltaPi_config hG S hd W hs _ hD Jf, P.Delta2pi_config hG S hd ΩD hΩD W hM hs hB hW,
      P.piF1_isoForm hG t W hW' _ hD, P.piF1_isoForm hG t W hW' _ hD,
      ← P.isoFormL_apply, ← P.isoFormL_apply, ← P.isoFormL_apply, ← map_add, ← map_sub, P.isoFormL_apply,
      map_sub (SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD)), map_add (SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD))]
  have hT : (SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD) * WalkLocal.dirichletG1Operator hG ΩD (P.config t W)
      (RetainedUnit.isoForm P t W Jf) * SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD)) * E =
      E * (SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD) * WalkLocal.dirichletG1Operator hG ΩD W Jf *
        SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD)) := by
    refine LinearMap.ext fun A => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
      Module.End.mul_apply]
    exact hTa A
  rw [WalkLocal.dirichletG1, WalkLocal.dirichletG1,
    cinv_compress _ (WalkLocal.dirichletG1Operator hG ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf)) hP,
    cinv_compress _ (WalkLocal.dirichletG1Operator hG ΩD W Jf) hP]
  exact SFCov.cinv_conj (SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD))
    (SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD) * WalkLocal.dirichletG1Operator hG ΩD W Jf *
      SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD))
    (SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD) * WalkLocal.dirichletG1Operator hG ΩD (P.config t W)
      (RetainedUnit.isoForm P t W Jf) * SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD)) E Ei h1 h2 hPA hT B

include hΩD hM in
/-- **`H₁ = G₁Q^*(QG₁Q^*)^{-1}_{layer}` is transported** at `(rW, J')`. -/
theorem H1_config (hs : P.SeqIso S hd W) (hB : P.BseqIso S hd W) (hW : ∀ μ x, W μ x ∈ G.complexified)
    (Jf : Form1 N (SequenceAverages.N0 S)) (ν : LBond S → Mat) :
    WalkLocal.dirichletH1 hG ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf) (P.isoLB S hd W ν) =
      RetainedUnit.isoForm P t W (WalkLocal.dirichletH1 hG ΩD W Jf ν) :=
  P.layerResponse_config hG S hd ΩD hΩD W hM hs _ _
    (fun A => P.G1_config hG S hd ΩD hΩD W hM hs hB hW Jf A) ν

include hΩD hM in
/-- **The first term `(QG₁Q^*)^{-1} - 𝖺` is transported** (`layerInverse_config`, the weight depending on the scale
only). -/
theorem firstOpGen_config (hs : P.SeqIso S hd W) (hB : P.BseqIso S hd W) (hW : ∀ μ x, W μ x ∈ G.complexified)
    (Jf : Form1 N (SequenceAverages.N0 S)) (ν : LBond S → Mat) :
    WalkLocal.retainedLayerInverseL hG ΩD (P.config t W)
        (WalkLocal.dirichletG1 hG ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf)) (P.isoLB S hd W ν) -
      ConcretePairing.mulW (fun c : LBond S => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) (P.isoLB S hd W ν) =
      P.isoLB S hd W (WalkLocal.retainedLayerInverseL hG ΩD W (WalkLocal.dirichletG1 hG ΩD W Jf) ν -
        ConcretePairing.mulW (fun c : LBond S => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) ν) := by
  rw [P.layerInverse_config hG S hd ΩD hΩD W hM hs _ _ (fun A => P.G1_config hG S hd ΩD hΩD W hM hs hB hW Jf A),
    P.isoLB_mulW S hd W _ (fun c => rfl)]
  funext c'
  obtain ⟨c, rfl⟩ := (P.lbEquiv S hd).surjective c'
  simp only [Pi.sub_apply, P.isoLB_img, P.lbVal_eq]
  unfold coefM
  split_ifs
  · rw [Ad_sub, neg_sub, neg_sub_neg]
  · rfl

end LayerIso

end SignedPerm
end RetainedSmallField
end CoreLean

end
