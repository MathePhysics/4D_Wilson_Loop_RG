module

public import CoreLean.JacZ
public import CoreLean.RetainedUnitAverageComplex
public import CoreLean.RetainedUnitBondMaps

@[expose] public section

/-!
# `lem:jacobian-factor`: the number `𝗓_c(𝐕)`

At a configuration `𝐕` and a bond `c = (y, y + Le_μ)`, `L⁴q_c` (`L4q`) and, for `g ∈ G`, `E(g) = L⁴q_cAd_g^{-1} - I` on
`𝔤^c` (`JacZ.Emap`). `zJ` is `-tr log(I + E(g))` at some `g ∈ G` with `‖E(g)‖ ≤ 1/4` (`0` if there is none); by
`JacZ.trLog_indep` it is the same for every such `g` (`zJ_eq`).

Under the hypothesis `BondHyp` of `lem:unit-average-bond` (`𝐕^u = e^{iA}` on the bonds of `B¹(c)`), `L⁴q_c =
(I + E_c)Ad_{u(z_c)}` with `‖E_c‖ ≤ 1/32` (`qc_formula`), and `E_c` preserves `𝔤^c` (`qc_mem_lieC`); so `g = u(z_c)` is
admissible (`norm_Emap_bond`). Then `|𝗓_c| ≤ d/3` (`norm_zJ_le`, `|tr T| ≤ d‖T‖`, `‖log(I + E)‖ ≤ (1/4)/(3/4)`) and
`(σ₀ det(Lq_c))^{-1} = σ₀^{-1}L^{3d}e^{𝗓_c}` (`det_formula`: `exp tr log(I + E) = det(I + E) = det(L⁴q_c) det Ad_g^{-1}`,
`det Ad_g = 1`, `det(L⁴q_c) = L^{3d} det(Lq_c)`), with the determinants on `𝔤^c` and `d = dim 𝔤`.
-/

open Matrix Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace JacF

open RelativeAverage JacLog JacReal JacZ RetainedUnit AverageHolo

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ}

/-- `L⁴q_c`. -/
def L4q (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) : Mat →L[ℂ] Mat :=
  (((2 * h + 1 : ℕ) : ℂ) ^ 4) • qc V y μ h

/-- `Lq_c`. -/
def Lq (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) : Mat →L[ℂ] Mat := ((2 * h + 1 : ℕ) : ℂ) • qc V y μ h

open Classical in
/-- **`𝗓_c(𝐕) = -tr log(I + E_c)`** (`eq:jacobian-term`), at an admissible `g = u(z_c)`. -/
def zJ (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) : ℂ :=
  if hex : ∃ g ∈ G.carrier, ‖Emap hG (L4q V y μ h) g‖ ≤ 1 / 4 then
    -trL (logOne (Emap hG (L4q V y μ h) hex.choose)) else 0

/-- **`𝗓_c` is `-tr log(I + E(g))` for every admissible `g`** (`lem:jacobian-factor`(i)). -/
theorem zJ_eq (hconn : IsConnected (G.carrier : Set GLN)) {V : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ}
    {g : GLN} (hg : g ∈ G.carrier) (hE : ‖Emap hG (L4q V y μ h) g‖ ≤ 1 / 4) :
    zJ hG V y μ h = -trL (logOne (Emap hG (L4q V y μ h) g)) := by
  have hex : ∃ g ∈ G.carrier, ‖Emap hG (L4q V y μ h) g‖ ≤ 1 / 4 := ⟨g, hg, hE⟩
  have e : zJ hG V y μ h = -trL (logOne (Emap hG (L4q V y μ h) hex.choose)) := by
    unfold zJ; simp only [hex, ↓reduceDIte]
  rw [e, trLog_indep hG hconn _ hex.choose_spec.1 hg hex.choose_spec.2 hE]

lemma finrank_VC : Module.finrank ℂ (VC hG) = Module.finrank ℝ (VR hG) := by
  rw [Module.finrank_eq_card_basis (basisC hG), Fintype.card_fin]

/-- **`|𝗓_c| ≤ d/3`** (`lem:jacobian-factor`(ii)). -/
theorem norm_zJ_le (hconn : IsConnected (G.carrier : Set GLN)) {V : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ}
    {g : GLN} (hg : g ∈ G.carrier) (hE : ‖Emap hG (L4q V y μ h) g‖ ≤ 1 / 4) :
    ‖zJ hG V y μ h‖ ≤ Module.finrank ℝ (VR hG) / 3 := by
  rw [zJ_eq hG hconn hg hE, norm_neg]
  have hE1 : ‖Emap hG (L4q V y μ h) g‖ < 1 := by linarith
  have hlog := norm_logOne_le hE1
  have hlog' : ‖logOne (Emap hG (L4q V y μ h) g)‖ ≤ 1 / 3 := by
    refine hlog.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine (norm_trL_le _).trans ?_
  rw [finrank_VC hG]
  have hd : (0 : ℝ) ≤ Module.finrank ℝ (VR hG) := Nat.cast_nonneg _
  calc (Module.finrank ℝ (VR hG) : ℝ) * ‖logOne (Emap hG (L4q V y μ h) g)‖ ≤ Module.finrank ℝ (VR hG) * (1 / 3) :=
        mul_le_mul_of_nonneg_left hlog' hd
    _ = Module.finrank ℝ (VR hG) / 3 := by ring

lemma AdL_one : AdL (1 : GLN) = 1 := by
  ext1 X; simp [AdL_apply, Ad]

/-- **`det(Lq_c) = L^{-3d}e^{-𝗓_c}`** on `𝔤^c`: `exp tr log(I + E) = det(I + E) = det(L⁴q_c) det Ad_g^{-1}`,
`det Ad_g = 1`, `det(L⁴q_c) = L^{3d} det(Lq_c)`. -/
theorem detL_res_Lq (hconn : IsConnected (G.carrier : Set GLN)) {V : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ}
    {g : GLN} (hg : g ∈ G.carrier) (hE : ‖Emap hG (L4q V y μ h) g‖ ≤ 1 / 4) :
    detL (res hG (Lq V y μ h)) =
      (((2 * h + 1 : ℕ) : ℂ) ^ (3 * Module.finrank ℝ (VR hG)))⁻¹ * Complex.exp (-zJ hG V y μ h) := by
  set d := Module.finrank ℝ (VR hG)
  set L : ℂ := ((2 * h + 1 : ℕ) : ℂ)
  have hL0 : L ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hginv : g⁻¹ ∈ G.carrier := G.carrier.inv_mem hg
  have hpres : ∀ X ∈ G.lieC, AdL g⁻¹ X ∈ G.lieC := fun X hX => G.Ad_mem_lieC_of_mem hginv hX
  -- `exp(-𝗓_c) = det(I + E) = det(L⁴q_c)`
  have hE1 : ‖Emap hG (L4q V y μ h) g‖ < 1 := by linarith
  have hexp := exp_trL_logOne hE1
  have h1E : (1 : VC hG →L[ℂ] VC hG) + Emap hG (L4q V y μ h) g = res hG (L4q V y μ h) * adV hG g⁻¹ := by
    rw [Emap, res_mul hG _ _ hpres]; abel
  have hadV : detL (adV hG g⁻¹) = 1 := by
    rw [adV, res_eq_restrC hG _ hpres]
    exact det_restrC_Ad hG hconn hginv
  rw [h1E, detL_mul, hadV, mul_one] at hexp
  -- `det(L⁴q_c) = L^{3d} det(Lq_c)`
  have hsm : res hG (L4q V y μ h) = L ^ 3 • res hG (Lq V y μ h) := by
    rw [← resL_apply, ← resL_apply, ← map_smul, L4q, Lq, smul_smul, ← pow_succ]
  have hdet4 : detL (res hG (L4q V y μ h)) = L ^ (3 * d) * detL (res hG (Lq V y μ h)) := by
    rw [hsm, detL, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_VC hG, ← pow_mul]
    rfl
  rw [hdet4] at hexp
  have hz : zJ hG V y μ h = -trL (logOne (Emap hG (L4q V y μ h) g)) := zJ_eq hG hconn hg hE
  rw [hz, neg_neg, hexp, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hL0), one_mul]

/-- **`(σ₀ det(Lq_c))^{-1} = σ₀^{-1}L^{3d}e^{𝗓_c}`** (`lem:jacobian-factor`(ii)), the determinant on `𝔤^c`. -/
theorem det_formula (hconn : IsConnected (G.carrier : Set GLN)) {V : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ}
    {g : GLN} (hg : g ∈ G.carrier)
    (hE : ‖Emap hG (L4q V y μ h) g‖ ≤ 1 / 4) (σ₀ : ℂ) :
    (σ₀ * detL (res hG (Lq V y μ h)))⁻¹ =
      σ₀⁻¹ * ((2 * h + 1 : ℕ) : ℂ) ^ (3 * Module.finrank ℝ (VR hG)) * Complex.exp (zJ hG V y μ h) := by
  rw [detL_res_Lq hG hconn hg hE, mul_inv, mul_inv, inv_inv, ← Complex.exp_neg, neg_neg]
  ring

section Bond

variable [NeZero n] {h : ℕ} {rM : ℝ} {y : Site n} {μ : Fin 4} {V : Config N n}
  {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N n}
  (H : BondHyp G h rM y μ V u A)

include H

/-- **`L⁴q_c = (I + E_c)Ad_{u(z_c)}`** (`qc_formula`). -/
lemma L4q_eq (hrM : 0 < rM) : L4q V y μ h = (1 + Ec y μ h A) * AdL (u (zc y μ h)) := by
  rw [L4q, qc_formula H hrM, smul_smul]
  have : (((2 * h + 1 : ℕ) : ℂ)) ^ 4 * (((Lr h ^ 4)⁻¹ : ℝ) : ℂ) = 1 := by
    have hL0 : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast at hL0 ⊢
    exact mul_inv_cancel₀ (pow_ne_zero _ hL0)
  rw [this, one_smul]

/-- **`E(u(z_c)) = E_c`** read on `𝔤^c`. -/
lemma Emap_bond (hrM : 0 < rM) : Emap hG (L4q V y μ h) (u (zc y μ h)) = res hG (Ec y μ h A) := by
  rw [Emap, L4q_eq H hrM, mul_assoc, AdL_mul, mul_inv_cancel, AdL_one, mul_one, ← resL_apply, map_add, resL_apply,
    resL_apply, res_one]
  abel

include hG in
/-- **`E_c` preserves `𝔤^c`**, `q_c` and `Ad_{u(z_c)}^{-1}` preserving it (`qc_mem_lieC`). -/
lemma Ec_pres (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) : ∀ X ∈ G.lieC, Ec y μ h A X ∈ G.lieC := by
  intro X hX
  have hzc : u (zc y μ h) ∈ G.carrier := H.u_G _ (Or.inl (zc_Bm H.hn y μ))
  have e : Ec y μ h A = L4q V y μ h * AdL (u (zc y μ h))⁻¹ - 1 := by
    rw [L4q_eq H hrM, mul_assoc, AdL_mul, mul_inv_cancel, AdL_one, mul_one]; abel
  rw [e]
  simp only [sub_apply, mul_apply_eq_comp, one_apply_eq_self, L4q,
    smul_apply, AdL_apply]
  have h1 := qc_mem_lieC H hG hGc hr hLog hrM (G.Ad_mem_lieC_of_mem (G.carrier.inv_mem hzc) hX)
  exact (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).smul_mem _ h1) hX

/-- **`‖E(u(z_c))‖ ≤ 1/32`** on `𝔤^c` (`Ec_norm`). -/
lemma norm_Emap_bond (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) : ‖Emap hG (L4q V y μ h) (u (zc y μ h))‖ ≤ 1 / 32 := by
  rw [Emap_bond hG H hrM, res_eq_restrC hG _ (Ec_pres hG H hGc hr hLog hrM)]
  exact (norm_restrC_le hG _ _).trans (Ec_norm H hrM)

end Bond

section Generic

/-- **A family of continuous linear maps which is jointly analytic is analytic**: if `(x, b) ↦ T(x)b` is analytic at
`(x₀, 0)`, then `x ↦ T(x)` is analytic at `x₀` (`T(x) = D_bF(x, 0)`, the partial derivative of an analytic map). -/
theorem analyticAt_clm_of_uncurry {E B M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B]
    [NormedSpace ℂ B] [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M] {T : E → B →L[ℂ] M} {x₀ : E}
    (h : AnalyticAt ℂ (fun p : E × B => T p.1 p.2) (x₀, 0)) : AnalyticAt ℂ T x₀ := by
  set F : E × B → M := fun p => T p.1 p.2 with hF
  have hpair : AnalyticAt ℂ (fun x : E => (x, (0 : B))) x₀ := analyticAt_id.prod analyticAt_const
  have hD : AnalyticAt ℂ (fun x : E => (fderiv ℂ F (x, 0)).comp (ContinuousLinearMap.inr ℂ E B)) x₀ := by
    have h1 : AnalyticAt ℂ (fun x : E => fderiv ℂ F (x, 0)) x₀ :=
      AnalyticAt.comp (g := fderiv ℂ F) (f := fun x : E => (x, (0 : B))) h.fderiv hpair
    exact ((ContinuousLinearMap.compL ℂ B (E × B) M).flip (ContinuousLinearMap.inr ℂ E B)).analyticAt _ |>.comp h1
  refine hD.congr ?_
  have hev : ∀ᶠ x in 𝓝 x₀, AnalyticAt ℂ F (x, 0) :=
    hpair.continuousAt.eventually (h.eventually_analyticAt.mono fun p hp => hp) |>.mono fun x hx => hx
  filter_upwards [hev] with x hx
  have hd : HasFDerivAt (fun b : B => F (x, b)) ((fderiv ℂ F (x, 0)).comp (ContinuousLinearMap.inr ℂ E B)) 0 := by
    have hi : HasFDerivAt (fun b : B => (x, b)) (ContinuousLinearMap.inr ℂ E B) 0 :=
      (hasFDerivAt_const x 0).prodMk (hasFDerivAt_id 0)
    exact hx.differentiableAt.hasFDerivAt.comp 0 hi
  have hl : HasFDerivAt (fun b : B => F (x, b)) (T x) 0 := (T x).hasFDerivAt
  exact hd.unique hl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- **The logarithm commutes with a conjugation**: `log(I + PTP') = P log(I + T)P'` if `P'P = I`. -/
lemma logOne_conj {P P' T : V →L[ℂ] V} (h1 : P' * P = 1) (hT : ‖T‖ < 1) :
    logOne (P * T * P') = P * logOne T * P' := by
  have hpow : ∀ m : ℕ, (P * T * P') ^ (m + 1) = P * T ^ (m + 1) * P' := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih]
      calc P * T ^ (m + 1) * P' * (P * T * P') = P * T ^ (m + 1) * (P' * P) * T * P' := by noncomm_ring
        _ = P * T ^ (m + 2) * P' := by rw [h1, mul_one, pow_succ]; noncomm_ring
  have hs := summable_logOne hT
  unfold logOne
  simp only [hpow]
  rw [← hs.tsum_mul_left, ← (hs.mul_left P).tsum_mul_right]
  congr 1
  funext m
  rw [mul_smul_comm, smul_mul_assoc]

lemma trL_conj {P P' X : V →L[ℂ] V} (h1 : P' * P = 1) : trL (P * X * P') = trL X := by
  rw [trL_mul_comm, ← mul_assoc, h1, one_mul]

end Generic

/-- **`𝗓_c(e^{iX}V)` is holomorphic in `X`** (`lem:jacobian-factor`(iii)): near `X` the admissible `g = u(z_c)` of
`BondHyp` at `X` stays admissible (`‖E‖ ≤ 1/32` at `X`, continuity), so that `𝗓_c = -tr log(I + E)` with `E`
holomorphic in `X` (`analyticAt_clm_of_uncurry` from the joint holomorphy of `Q̃`) and `log` holomorphic. -/
theorem zJ_analyticAt [NeZero n] (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {r : ℝ}
    (hr : 0 < r)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    {h : ℕ} {rM : ℝ} (hrM : 0 < rM) {y : Site n} {μ : Fin 4} {V : Config N n} {X : Form1 N n}
    {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N n} (H : BondHyp G h rM y μ (moveC V X) u A)
    (hQ : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => Qt (moveC V p.1) y μ h p.2) (X, 0)) :
    AnalyticAt ℂ (fun X' => zJ hG (moveC V X') y μ h) X := by
  set g₀ := u (zc y μ h) with hg₀
  have hg : g₀ ∈ G.carrier := H.u_G _ (Or.inl (zc_Bm H.hn y μ))
  have hqan : AnalyticAt ℂ (fun X' => Qt (moveC V X') y μ h) X := analyticAt_clm_of_uncurry hQ
  set c : ℂ := ((2 * h + 1 : ℕ) : ℂ) ^ 4
  set Φ : (Form1 N n →L[ℂ] Mat) →L[ℂ] (VC hG →L[ℂ] VC hG) :=
    (resL hG).comp ((c • (ContinuousLinearMap.compL ℂ Mat Mat Mat).flip (AdL g₀⁻¹)).comp
      ((ContinuousLinearMap.compL ℂ Mat (Form1 N n) Mat).flip (deltaB (bZero y μ h)))) with hΦ
  have hEq : ∀ X', Emap hG (L4q (moveC V X') y μ h) g₀ = Φ (Qt (moveC V X') y μ h) - 1 := fun X' => by
    rw [Emap, hΦ]
    congr 2
  have hEan : AnalyticAt ℂ (fun X' => Emap hG (L4q (moveC V X') y μ h) g₀) X := by
    simp only [hEq]
    exact (Φ.analyticAt _).comp hqan |>.sub analyticAt_const
  have hE0 : ‖Emap hG (L4q (moveC V X) y μ h) g₀‖ < 1 / 4 :=
    (norm_Emap_bond hG H hGc hr hLog hrM).trans_lt (by norm_num)
  have hev : ∀ᶠ X' in 𝓝 X, ‖Emap hG (L4q (moveC V X') y μ h) g₀‖ < 1 / 4 :=
    (continuous_norm.continuousAt.comp hEan.continuousAt).eventually (gt_mem_nhds hE0)
  have hlog : AnalyticAt ℂ (fun X' => -trL (logOne (Emap hG (L4q (moveC V X') y μ h) g₀))) X := by
    have h1 := AnalyticAt.comp (g := logOne) (f := fun X' => Emap hG (L4q (moveC V X') y μ h) g₀)
      (analyticAt_logOne (hE0.trans (by norm_num))) hEan
    exact ((trL.analyticAt _).comp h1).neg
  refine hlog.congr ?_
  filter_upwards [hev] with X' hX'
  exact (zJ_eq hG hconn hg hX'.le).symm

lemma Lq_mem_lie {V : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ} (hqR : ∀ A ∈ G.lie, qc V y μ h A ∈ G.lie) :
    ∀ A ∈ G.lie, Lq V y μ h A ∈ G.lie := fun A hA => by
  have : Lq V y μ h A = ((((2 * h + 1 : ℕ) : ℝ)) : ℂ) • qc V y μ h A := by simp [Lq]
  rw [this]
  exact G.smul_mem_lie (hqR A hA) _

/-- **The real case** (`lem:jacobian-factor`(iv)): if `q_c` preserves `𝔤` and `𝔤^c`, then `𝗓_c` is real,
`det(Lq_c|_𝔤) = L^{-3d}e^{-𝗓_c} > 0`, and `-log(σ₀ det(Lq_c|_𝔤)) = 3d log L - log σ₀ + 𝗓_c` for `σ₀ > 0`. -/
theorem zJ_real (hconn : IsConnected (G.carrier : Set GLN)) {V : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ}
    (hqC : ∀ X ∈ G.lieC, qc V y μ h X ∈ G.lieC) (hqR : ∀ A ∈ G.lie, qc V y μ h A ∈ G.lie)
    {g : GLN} (hg : g ∈ G.carrier) (hE : ‖Emap hG (L4q V y μ h) g‖ ≤ 1 / 4) :
    (zJ hG V y μ h).im = 0 ∧
    0 < LinearMap.det (restrR hG (Lq V y μ h) (Lq_mem_lie hqR)) ∧
    ∀ σ₀ : ℝ, 0 < σ₀ → -Real.log (σ₀ * |LinearMap.det (restrR hG (Lq V y μ h) (Lq_mem_lie hqR))|) =
        3 * Module.finrank ℝ (VR hG) * Real.log (2 * h + 1) - Real.log σ₀ + (zJ hG V y μ h).re := by
  have hginv : g⁻¹ ∈ G.carrier := G.carrier.inv_mem hg
  set S : Mat →L[ℂ] Mat := L4q V y μ h * AdL g⁻¹ - 1 with hS
  have hSC : ∀ X ∈ G.lieC, S X ∈ G.lieC := fun X hX => by
    simp only [hS, sub_apply, mul_apply_eq_comp, one_apply_eq_self, L4q,
      smul_apply, AdL_apply]
    exact (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).smul_mem _
      (hqC _ (G.Ad_mem_lieC_of_mem hginv hX))) hX
  have hSR : ∀ A ∈ G.lie, S A ∈ G.lie := fun A hA => by
    simp only [hS, sub_apply, mul_apply_eq_comp, one_apply_eq_self, L4q,
      smul_apply, AdL_apply]
    have h1 := hqR _ (G.Ad_mem_lie hginv hA)
    refine hG.sub_mem ?_ hA
    have : ((2 * h + 1 : ℕ) : ℂ) ^ 4 = (((2 * h + 1 : ℕ) ^ 4 : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    exact G.smul_mem_lie h1 _
  have hEq : Emap hG (L4q V y μ h) g = res hG S := by rw [Emap, hS, res_sub, res_one]
  have hEn : ‖res hG S‖ < 1 := by rw [← hEq]; linarith
  obtain ⟨r, hr⟩ := trL_logOne_real hG S hSC hSR hEn
  have hz : zJ hG V y μ h = -(r : ℂ) := by rw [zJ_eq hG hconn hg hE, hEq, hr]
  -- the determinant
  have hLC : ∀ X ∈ G.lieC, Lq V y μ h X ∈ G.lieC := fun X hX => (G.lieCSubmodule hG).smul_mem _ (hqC X hX)
  set dR := LinearMap.det (restrR hG (Lq V y μ h) (Lq_mem_lie hqR))
  have hdet := detL_res_Lq hG hconn hg hE
  rw [res_eq_restrC hG _ hLC, detL, det_restrC hG _ hLC (Lq_mem_lie hqR), hz, neg_neg] at hdet
  set L : ℝ := 2 * h + 1 with hL
  have hL0 : 0 < L := by positivity
  set d := Module.finrank ℝ (VR hG)
  have hdR : dR = (L ^ (3 * d))⁻¹ * Real.exp r := by
    apply Complex.ofReal_injective
    rw [hdet, hL]
    push_cast
    ring
  have hpos : 0 < dR := by rw [hdR]; positivity
  refine ⟨by rw [hz]; simp, hpos, fun σ₀ hσ₀ => ?_⟩
  rw [abs_of_pos hpos, hdR, hz, Complex.neg_re, Complex.ofReal_re, Real.log_mul hσ₀.ne' (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos r).ne', Real.log_inv, Real.log_pow, Real.log_exp]
  push_cast
  ring

/-- **The invariance under a conjugation** (`lem:jacobian-factor`(v)): if `L⁴q_c(𝐕'')Ad_a = Ad_bL⁴q_c(𝐕)` with
`a, b ∈ G`, `q_c(𝐕)` preserves `𝔤^c`, and some `g ∈ G` is admissible at `𝐕`, then `𝗓_c(𝐕'') = 𝗓_c(𝐕)`:
`E''(bga^{-1}) = Ad_bE(g)Ad_b^{-1}`. -/
theorem zJ_conj (hconn : IsConnected (G.carrier : Set GLN)) {V V'' : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ}
    (hqC : ∀ X ∈ G.lieC, qc V y μ h X ∈ G.lieC) {a b : GLN} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier)
    (hcov : L4q V'' y μ h * AdL a = AdL b * L4q V y μ h) {g : GLN} (hg : g ∈ G.carrier)
    (hE : ‖Emap hG (L4q V y μ h) g‖ ≤ 1 / 4) : zJ hG V'' y μ h = zJ hG V y μ h := by
  have hginv : g⁻¹ ∈ G.carrier := G.carrier.inv_mem hg
  have hbinv : b⁻¹ ∈ G.carrier := G.carrier.inv_mem hb
  set g'' := b * g * a⁻¹ with hg''
  have hg''G : g'' ∈ G.carrier := G.carrier.mul_mem (G.carrier.mul_mem hb hg) (G.carrier.inv_mem ha)
  set P := adV hG b
  set P' := adV hG b⁻¹
  have hPP : P' * P = 1 := by
    show res hG (AdL b⁻¹) * res hG (AdL b) = 1
    rw [← res_mul hG _ _ fun X hX => G.Ad_mem_lieC_of_mem hb hX, AdL_mul, inv_mul_cancel, AdL_one,
      res_one]
  have hPP' : P * P' = 1 := by
    show res hG (AdL b) * res hG (AdL b⁻¹) = 1
    rw [← res_mul hG _ _ fun X hX => G.Ad_mem_lieC_of_mem hbinv hX, AdL_mul, mul_inv_cancel, AdL_one,
      res_one]
  have hM : ∀ X ∈ G.lieC, (L4q V y μ h * AdL g⁻¹) X ∈ G.lieC := fun X hX => by
    simp only [mul_apply_eq_comp, L4q, smul_apply, AdL_apply]
    exact (G.lieCSubmodule hG).smul_mem _ (hqC _ (G.Ad_mem_lieC_of_mem hginv hX))
  have hkey : Emap hG (L4q V'' y μ h) g'' = P * Emap hG (L4q V y μ h) g * P' := by
    have e1 : L4q V'' y μ h * AdL g''⁻¹ = AdL b * (L4q V y μ h * AdL g⁻¹) * AdL b⁻¹ := by
      have : AdL g''⁻¹ = AdL a * AdL g⁻¹ * AdL b⁻¹ := by
        rw [hg'', AdL_mul, AdL_mul]; congr 1; group
      rw [this, ← mul_assoc, ← mul_assoc, hcov, mul_assoc (AdL b), mul_assoc]
    rw [Emap, Emap, e1, res_mul hG _ _ fun X hX => G.Ad_mem_lieC_of_mem hbinv hX, res_mul hG _ _ hM, mul_sub,
      sub_mul, mul_one, hPP']
    rfl
  have hn : ‖P * Emap hG (L4q V y μ h) g * P'‖ ≤ 1 / 4 := by
    have hP := norm_adV_le hG hb
    have hP' := norm_adV_le hG hbinv
    calc ‖P * Emap hG (L4q V y μ h) g * P'‖ ≤ ‖P‖ * ‖Emap hG (L4q V y μ h) g‖ * ‖P'‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * (1 / 4) * 1 := by gcongr
      _ = 1 / 4 := by norm_num
  rw [zJ_eq hG hconn hg''G (by rw [hkey]; exact hn), zJ_eq hG hconn hg hE, hkey,
    logOne_conj hPP (by linarith), trL_conj hPP]

end JacF
end CoreLean

end
