module

public import Mathlib.Logic.Function.DependsOn
public import CoreLean.WilsonLoop.Core.GaugeWard
public import CoreLean.WilsonLoop.Core.SecondOrder
public import CoreLean.WilsonLoop.Core.SmoothPairSpace
public import CoreLean.WilsonLoop.Core.PairSpaceNearTrivial
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic
public import CoreLean.WilsonLoop.GaugeGroup.AdExp
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.PiApply
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# Ward identity for a pair with free second entry

Core `lem:cell-smooth`, "The quadratic part". In the real gauge chart the second entry
is conjugated at the initial site. Its derivative in the gauge direction is zero at
the trivial pair. Complex bilinearity then gives the identity for complex pairs.

## Main definitions

`pairGaugeChart` varies the gauge in the exponential coordinates of `pairExp`.
`RegularFamily.pairTerm` reads a term in these coordinates.

## Main statements

`RegularFamily.IsRegular.pairTerm_ward` shows that the Hessian kills gradient directions.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup LieSpace

variable {N n : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- Bond indices for the exponent and the free second entry in `lem:cell-smooth`. -/
abbrev CellPairIdx (n : ℕ) := (Fin 4 × Site n) ⊕ (Fin 4 × Site n)

/-- The gauge direction `(∂λ,0)` at the trivial pair in `lem:cell-smooth`. -/
def pairGradient {V : Type*} [AddCommGroup V] [Module ℝ V] (l : Site n → V) :
    CellPairIdx n → V :=
  Sum.elim (bondGradient V l) 0

variable (hG) in
/-- The real gauge chart of a pair in `lem:cell-smooth`. -/
def pairGaugeChart (l : Site n → ℝ) (X : LieSpace hG) (Y : CellPairIdx n → LieSpace hG)
    (p : ℝ × ℝ) : CellPairIdx n → LieSpace hG :=
  Sum.elim (gaugeChart hG l X (fun b ↦ Y (.inl b)) p)
    (fun b ↦ adExp hG ((p.1 * l b.2) • X) (p.2 • Y (.inr b)))

section Chart

variable [NeZero n] [CompactSpace G.carrier]
variable (l : Site n → ℝ) (X : LieSpace hG) (Y : CellPairIdx n → LieSpace hG)

omit [NeZero n] [CompactSpace G.carrier] in
private theorem pairGaugeChart_zero : pairGaugeChart hG l X Y 0 = 0 := by
  funext i
  cases i <;> simp [pairGaugeChart, gaugeChart_zero]

private theorem contDiffAt_pairGaugeChart :
    ContDiffAt ℝ 2 (pairGaugeChart hG l X Y) 0 := by
  refine contDiffAt_pi.mpr fun i ↦ ?_
  cases i with
  | inl b => exact contDiffAt_pi.mp (contDiffAt_gaugeChart l X (fun b ↦ Y (.inl b))) b
  | inr b =>
    have h : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (p.1 * l b.2) • X) 0 := by fun_prop
    exact ((contDiffAt_adExp _).comp 0 h).clm_apply
      (show ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ p.2 • Y (.inr b)) 0 by fun_prop)

private theorem fderiv_pairGaugeChart_fst :
    fderiv ℝ (pairGaugeChart hG l X Y) 0 (1, 0) = -pairGradient (fun x ↦ l x • X) := by
  have hd := (contDiffAt_pairGaugeChart l X Y).differentiableAt (by decide)
  funext i
  rw [fderiv_apply_apply hd]
  cases i with
  | inl b =>
    have h := (contDiffAt_gaugeChart (k := 1) l X (fun b ↦ Y (.inl b))).differentiableAt
      one_ne_zero
    exact (fderiv_apply_apply h (1, 0) b).symm.trans
      (congrFun (fderiv_gaugeChart_fst l X (fun b ↦ Y (.inl b))) b)
  | inr b =>
    refine (differentiableAt_pi.mp hd (.inr b)).fderiv_apply_eq_of_eventuallyEq_add_smul ?_
    filter_upwards with s
    simp [pairGaugeChart, pairGradient]

private theorem fderiv_pairGaugeChart_snd :
    fderiv ℝ (pairGaugeChart hG l X Y) 0 (0, 1) = Y := by
  have hd := (contDiffAt_pairGaugeChart l X Y).differentiableAt (by decide)
  funext i
  rw [fderiv_apply_apply hd]
  cases i with
  | inl b =>
    have h := (contDiffAt_gaugeChart (k := 1) l X (fun b ↦ Y (.inl b))).differentiableAt
      one_ne_zero
    exact (fderiv_apply_apply h (0, 1) b).symm.trans
      (congrFun (fderiv_gaugeChart_snd l X (fun b ↦ Y (.inl b))) b)
  | inr b =>
    refine (differentiableAt_pi.mp hd (.inr b)).fderiv_apply_eq_of_eventuallyEq_add_smul ?_
    filter_upwards with s
    simp [pairGaugeChart]

end Chart

variable [NeZero n] [CompactSpace G.carrier]

private theorem polarisation_pairGradient {f : (CellPairIdx n → LieSpace hG) → ℂ}
    (hf : ContDiffAt ℝ 2 f 0) (hf₀ : fderiv ℝ f 0 = 0)
    (hg : ∀ (k : Site n → ℝ) (X : LieSpace hG) (B : CellPairIdx n → LieSpace hG),
      ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), f (pairGaugeChart hG k X B p) = f (p.2 • B))
    (l : Site n → LieSpace hG) (Y : CellPairIdx n → LieSpace hG) :
    polarisation f (pairGradient l) Y = 0 := by
  classical
  have core (k : Site n → ℝ) (X : LieSpace hG) :
      polarisation f (pairGradient fun x ↦ k x • X) Y = 0 := by
    have h0 : Tendsto (fun p : ℝ × ℝ ↦ ((0 : ℝ), p.2)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_snd).tendsto' 0 0 rfl
    have h := polarisation_eq_zero_of_comp_eventuallyEq hf hf₀ (contDiffAt_pairGaugeChart k X Y)
      (pairGaugeChart_zero k X Y) (by
        filter_upwards [hg k X Y, h0.eventually (hg k X Y)] with p h₁ h₂
        exact h₁.trans h₂.symm)
    rwa [fderiv_pairGaugeChart_fst, fderiv_pairGaugeChart_snd, map_neg,
      neg_apply, neg_eq_zero] at h
  set e := stdOrthonormalBasis ℝ (LieSpace hG)
  have hl : pairGradient l = ∑ i, pairGradient (fun x ↦ inner ℝ (e i) (l x) • e i) := by
    have he : l = ∑ i, fun x ↦ inner ℝ (e i) (l x) • e i := by
      funext x
      rw [Finset.sum_apply, e.sum_repr']
    funext b
    cases b with
    | inl b =>
      simp only [Finset.sum_apply, pairGradient, Sum.elim_inl]
      conv => lhs; rw [he, map_sum, Finset.sum_apply]
    | inr b => simp [pairGradient]
  rw [hl, map_sum, sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ core _ _

omit [CompactSpace G.carrier] in
private theorem split_realField {I : Type*} [Finite I] (Y : I → G.lieCSubmodule hG) :
    ∃ A B : I → LieSpace hG, Y = realField hG I A + Complex.I • realField hG I B := by
  choose p hp using fun i ↦ (prodEquivLieC hG).surjective (Y i)
  exact ⟨fun i ↦ (p i).1, fun i ↦ (p i).2, funext fun i ↦
    ((hp i).symm).trans (Subtype.ext rfl)⟩

/-- Core `lem:cell-smooth`, "The quadratic part". The complex Hessian of a function
invariant along real gauges kills gradients, with arbitrary second entry in `Y`. -/
theorem fderiv_fderiv_pairGradient_eq_zero (hsimple : G.IsSimple)
    {F : (CellPairIdx n → G.lieCSubmodule hG) → ℂ} (hf : ContDiffAt ℂ 2 F 0)
    (ha : ∀ w : G.carrier, ∀ᶠ B in 𝓝 (0 : CellPairIdx n → LieSpace hG),
      F (realField hG _ (adField hG _ w B)) = F (realField hG _ B))
    (hg : ∀ (k : Site n → ℝ) (X : LieSpace hG) (B : CellPairIdx n → LieSpace hG),
      ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), F (realField hG _ (pairGaugeChart hG k X B p)) =
        F (realField hG _ (p.2 • B)))
    (l : Site n → G.lieCSubmodule hG) (Y : CellPairIdx n → G.lieCSubmodule hG) :
    fderiv ℂ (fderiv ℂ F) 0 (pairGradient l) Y = 0 := by
  let T := realField hG (CellPairIdx n)
  have hF := hf.restrict_scalars ℝ
  have hft : ContDiffAt ℝ 2 (F ∘ T) 0 := by
    apply ContDiffAt.comp _ _ T.contDiff.contDiffAt
    rwa [map_zero]
  have hft₀ := fderiv_eq_zero_of_comp_adField hsimple (F := F ∘ T) ha
  have h (k : Site n → LieSpace hG) (B : CellPairIdx n → LieSpace hG) :
      fderiv ℂ (fderiv ℂ F) 0 (T (pairGradient k)) (T B) = 0 := by
    have h' := polarisation_pairGradient hft hft₀ hg k B
    rwa [polarisation_comp hF T.contDiff.contDiffAt (map_zero T), T.fderiv,
      polarisation_continuousLinearMap, zero_apply,
      zero_apply, map_zero, add_zero, polarisation_apply,
      hf.fderiv_fderiv_restrictScalars_apply] at h'
  obtain ⟨u, v, hl⟩ := split_realField l
  have hd : pairGradient l = T (pairGradient u) + Complex.I • T (pairGradient v) := by
    rw [hl]
    funext b
    cases b with
    | inl b =>
      change _ - _ = LieSpace.toLieC hG (_ - _) + Complex.I • LieSpace.toLieC hG (_ - _)
      simp only [map_sub, Pi.add_apply, Pi.smul_apply, smul_sub]
      exact add_sub_add_comm _ _ _ _
    | inr b => exact (show (0 : G.lieCSubmodule hG) =
        LieSpace.toLieC hG 0 + Complex.I • LieSpace.toLieC hG 0 by simp)
  obtain ⟨A, B, hY⟩ := split_realField Y
  rw [hd, hY]
  simp only [map_add, map_smul, add_apply,
    smul_apply, T, h, smul_zero, add_zero]

/-! ### A regular term in the chart at the trivial pair -/

/-- The two copies of the bonds of `Q` read by the free pair chart in `lem:cell-smooth`. -/
def cellPairBonds (Q : Finset (Site n)) : Set (CellPairIdx n) :=
  {i | Sum.elim (· ∈ bondsIn Q) (· ∈ bondsIn Q) i}

@[simp]
theorem inl_mem_cellPairBonds {Q : Finset (Site n)} {b : Fin 4 × Site n} :
    Sum.inl b ∈ cellPairBonds Q ↔ b ∈ bondsIn Q := Iff.rfl

@[simp]
theorem inr_mem_cellPairBonds {Q : Finset (Site n)} {b : Fin 4 × Site n} :
    Sum.inr b ∈ cellPairBonds Q ↔ b ∈ bondsIn Q := Iff.rfl

variable (hG) in
/-- Core `lem:cell-smooth`. The pair of an exponent (in units of `a₀ B`) and a
free second entry, restricted to the bonds of `Q`. -/
def pairExp (Q : Finset (Site n)) (V : CellPairIdx n → G.lieCSubmodule hG) : PairOn N Q :=
  ⟨fun b ↦ expU (Complex.I • (V (.inl b.val)).val), fun b ↦ (V (.inr b.val)).val⟩

omit [CompactSpace G.carrier] in
/-- The free pair chart is holomorphic in the ambient matrix entries. -/
theorem differentiable_pairExp (Q : Finset (Site n)) :
    Differentiable ℂ (fun V ↦ (pairExp hG Q V).toAmbient) := by
  have h (i : CellPairIdx n) : Differentiable ℂ
      (fun V : CellPairIdx n → G.lieCSubmodule hG ↦ (V i).val) :=
    (G.lieCSubmodule hG).subtypeL.differentiable.comp (differentiable_apply i)
  unfold PairOn.toAmbient pairExp
  refine Differentiable.prodMk (differentiable_pi.mpr fun b ↦ ?_)
    (differentiable_pi.mpr fun b ↦ h (.inr b.val))
  simp only [expU_val]
  exact fun w ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp w
    ((h (.inl b.val) w).fun_const_smul Complex.I)

omit [CompactSpace G.carrier] in
private theorem pairExp_adField (Q : Finset (Site n)) (w : G.carrier)
    (B : CellPairIdx n → LieSpace hG) :
    pairExp hG Q (realField hG _ (adField hG _ w B)) =
      (pairExp hG Q (realField hG _ B)).gauge (fun _ ↦ w) := by
  ext b : 2
  · exact congrArg Subtype.val (expChart_adHom w (B (.inl b.val)))
  · rfl

private theorem eventually_pairExp_pairGaugeChart (Q : Finset (Site n)) (l : Site n → ℝ)
    (X : LieSpace hG) (B : CellPairIdx n → LieSpace hG) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ),
      pairExp hG Q (realField hG _ (pairGaugeChart hG l X B p)) =
        (pairExp hG Q (realField hG _ (p.2 • B))).gauge (fun x ↦ expGauge l X p.1 x) := by
  filter_upwards [eventually_expField_gaugeChart l X (fun b ↦ B (.inl b))] with p hp
  ext b : 2
  · have h := congrFun (congrFun hp b.1.1) b.1.2
    simp only [gaugeField, GField.gauge, expField_apply, Pi.one_apply, mul_one] at h
    exact congrArg Subtype.val h
  · rfl

open RetainedSmallField

variable [NeZero N] [ConnectedSpace G.carrier]
    {L : ℕ} {P₀ : DerivedConstants G.lieInput_of_compactSpace L} {α₀ α₁ : ℝ}
    {C : CubeSystem} {j : ℕ}

/-- Core `lem:cell-smooth`, "The quadratic part". Near zero the second entry may
vary freely. Represent it by `(0,0,p)` to obtain membership in the space of pairs. -/
theorem eventually_pairExp_mem_pairSpace (hL : 28 ≤ L) (hP₀ : P₀.Good)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (P : PairSpaceParams N C G) (e : C.L = L)
    (hP : P.setting.consts.SameNumbers P₀) (hj : j ≤ C.k) (Q : Finset (Site C.size)) :
    ∀ᶠ V in 𝓝 0, pairExp hG Q V ∈ pairSpace P j Q α₀ α₁ α₀ := by
  obtain ⟨ρ, hρ, hmem⟩ := exists_mem_pairSpace_of_isFieldOfSize hL hP₀ hα₀ hα₁
  let A : (CellPairIdx C.size → G.lieCSubmodule hG) → Form1 N C.size :=
    fun V μ x ↦ (C.spacing 0 : ℂ)⁻¹ • (V (.inl (μ, x))).val
  have hA : Tendsto A (𝓝 0) (𝓝 0) := by
    have hc : Continuous A := by unfold A; fun_prop
    exact hc.tendsto' 0 0 (by ext; simp [A])
  have hJ : ∀ᶠ V in 𝓝 (0 : CellPairIdx C.size → G.lieCSubmodule hG),
      ∀ b : Fin 4 × Site C.size, C.spacing j ^ 3 * ‖(V (.inr b)).val‖ < ρ :=
    eventually_all.mpr fun b ↦ by
      have hc : Continuous fun V : CellPairIdx C.size → G.lieCSubmodule hG ↦
          C.spacing j ^ 3 * ‖(V (.inr b)).val‖ := by fun_prop
      exact hc.continuousAt.eventually_lt_const (by simpa using hρ)
  filter_upwards [hA.eventually (eventually_isShiftOfSize_one C.toScales Q j le_rfl hρ), hJ]
    with V hs hp
  refine hmem P e hP hj (A := A V) (fun b _ ↦ (G.lieCSubmodule hG).smul_mem _
    (V (.inl b)).property) ?_ hs.isFieldOfSize (fun b ↦ (V (.inr b.val)).property) ?_
  · intro b
    have ha : (C.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast (C.spacing_pos 0).ne'
    simp only [A, pairExp, smul_smul, mul_inv_cancel_right₀ ha]
  · refine ⟨SecondEntryForms.ofP (fun μ x ↦ (V (.inr (μ, x))).val),
      SecondEntryForms.isFormOf_ofP (fun b _ ↦ (V (.inr b)).property) (fun _ _ ↦ rfl),
      SecondEntryForms.isOfSizeOn_ofP hρ.le (fun b _ _ ↦ (hp b).le)⟩

namespace RegularFamily

variable {P : PairSpaceParams N C G} {hj : j ≤ C.k}
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {E₀ κ : ℝ}
    {X : Finset (C.pi j hj).Idx} {z : (C.cells j hj).Idx}

/-- Core `lem:cell-smooth`, "The third order". A regular term in the free pair chart. -/
def pairTerm (E : RegularFamily N (C.pi j hj) (C.cells j hj)) (hG : G.LieInput)
    (X : Finset (C.pi j hj).Idx) (z : (C.cells j hj).Idx)
    (V : CellPairIdx C.size → G.lieCSubmodule hG) : ℂ :=
  E X (pairExp hG ((C.pi j hj).unionSites X) V) z

omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- A regular term reads only the two fields on the bonds of its domain
(Supplement `prop:theorem-two-pullback` (i)). -/
theorem dependsOn_pairTerm (hG : G.LieInput) :
    DependsOn (E.pairTerm hG X z) (cellPairBonds ((C.pi j hj).unionSites X)) := by
  intro V W h
  have h₁ (b : bondsIn ((C.pi j hj).unionSites X)) : V (.inl b.1) = W (.inl b.1) :=
    h _ (inl_mem_cellPairBonds.mpr b.2)
  have h₂ (b : bondsIn ((C.pi j hj).unionSites X)) : V (.inr b.1) = W (.inr b.1) :=
    h _ (inr_mem_cellPairBonds.mpr b.2)
  simp only [pairTerm, pairExp, h₁, h₂]

/-- Core `lem:cell-smooth`, "The third order" and "The quadratic part". At the
trivial pair the term is analytic, its first derivative is zero and its Hessian
annihilates gradients in the first entry, against every complex direction. -/
theorem IsRegular.pairTerm_ward
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hsimple : G.IsSimple) (hL : 28 ≤ L) (hP₀ : P₀.Good) (e : C.L = L)
    (hP : P.setting.consts.SameNumbers P₀) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hX : X ∈ Cubes.domains (C.pi j hj).num)
    (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X)) :
    AnalyticAt ℂ (E.pairTerm P.setting.hG X z) 0 ∧
    fderiv ℂ (E.pairTerm P.setting.hG X z) 0 = 0 ∧
    ∀ l Y, fderiv ℂ (fderiv ℂ (E.pairTerm P.setting.hG X z)) 0 (pairGradient l) Y = 0 := by
  let Q := (C.pi j hj).unionSites X
  let T := realField P.setting.hG (CellPairIdx C.size)
  have hmem := eventually_pairExp_mem_pairSpace (hG := P.setting.hG) hL hP₀ hα₀ hα₁ P e hP hj Q
  have hr := (T.continuous.tendsto' 0 0 (map_zero T)).eventually hmem
  have ha : AnalyticAt ℂ (E.pairTerm P.setting.hG X z) 0 := by
    obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.mp hmem
    refine ((hE.holomorphicNear X hX z hz).holomorphicOn.differentiableOn_comp (U := V)
      (φ := pairExp P.setting.hG Q) (differentiable_pairExp Q).differentiableOn
      (fun v hv ↦ ⟨hV v hv, ?_⟩)).analyticAt_of_finiteDimensional (hVo.mem_nhds hV0)
    obtain ⟨_, _, hrep, -⟩ := hV v hv
    exact fun b ↦ ⟨hrep.U_mem_complexified P.setting.hG b, hrep.J_mem b⟩
  have hinv (w : G.carrier) : ∀ᶠ B in 𝓝 0,
      E.pairTerm P.setting.hG X z (T (adField P.setting.hG _ w B)) =
        E.pairTerm P.setting.hG X z (T B) := by
    filter_upwards [hr] with B hB
    unfold pairTerm T
    rw [pairExp_adField]
    exact hE.gauge_invariant _ hX _ hz _ hB _ (fun _ ↦ w.property)
  refine ⟨ha, fderiv_eq_zero_of_adInvariant hsimple ha.differentiableAt hinv,
    fderiv_fderiv_pairGradient_eq_zero hsimple ha.contDiffAt hinv ?_⟩
  intro k A B
  have ht : Tendsto (fun p : ℝ × ℝ ↦ p.2 • B) (𝓝 0) (𝓝 0) :=
    (continuous_snd.smul continuous_const).tendsto' 0 0 (zero_smul ℝ B)
  filter_upwards [ht.eventually hr, eventually_pairExp_pairGaugeChart Q k A B] with p hp he
  unfold pairTerm
  rw [he]
  exact hE.gauge_invariant _ hX _ hz _ hp _ (fun x ↦ (expGauge k A p.1 x).property)

end RegularFamily

end CoreLean.WilsonLoop
