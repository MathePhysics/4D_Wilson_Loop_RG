module

public import CoreLean.WilsonLoop.Core.TrivialCoordinates
public import CoreLean.WilsonLoop.Core.LinearGauge
public import CoreLean.WilsonLoop.Core.RegularFields

/-!
# The transform of the pair of a finer scale

The proof of `prop:finer-second-order` (Core, `BALABAN_CORE.tex`): the pair of a quintuple `Q = (𝐀, 𝐁₀, K₀, ψ₀, p₀)`, whose
forms are nearly constant on `Z`, is carried by the gauge transformation `g` of `lem:linear-gauge`, for the constants
`C_ν = 𝐀(b_ν) + 𝐁₀(b_ν)`, to the pair of a quintuple `P₁` whose numbers are of the second order.

* `omega`: the function `Ω`, `norm_omega_sub_le` (`eq:omega-bounds`).
* `Quint.hatA`, `Quint.hatp`: the quintuple `P̂`; `Quint.fin`: the quintuple `P₁`, cut to `Z`.
* `Quint.fin_cfg`, `Quint.fin_second`: the pair of `P₁` is the transform of the pair of `Q` on `Z`.
-/

@[expose] public section

open Set NormedSpace
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational PairConcrete
  LatticePaths GaugeGroup

/-! ### The function `Ω` -/

section Omega

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`Ω(α, β, c) = i⁻¹ log(e^{iα}e^{iβ}e^{-i(β + c)}) - (α - c)`**. -/
def omega (α β c : Mat) : Mat := psi α (psi β (-(β + c))) - (α - c)

/-- The first order of `Ψ`: `‖Ψ(X, Y) - X - Y‖ ≤ 256‖X‖‖Y‖`. -/
lemma norm_psi_sub_sub_le {X Y : Mat} (hX : ‖X‖ ≤ 1 / 32) (hY : ‖Y‖ ≤ 1 / 32) :
    ‖psi X Y - X - Y‖ ≤ 256 * (‖Y‖ * ‖X‖) := by
  have h0 : ‖(0 : Mat)‖ ≤ 1 / 32 := by rw [norm_zero]; norm_num
  have h := psi_lipschitz h0 h0 hX hY
  rw [psi_zero_zero, sub_zero, sub_zero, sub_zero, norm_zero, zero_mul, add_zero] at h
  exact h

/-- The inner value of `Ω` is close to `-c`. -/
lemma norm_inner_le {β c : Mat} {r : ℝ} (hr : r ≤ 1 / 1024) (hβ : ‖β‖ ≤ r) (hc : ‖c‖ ≤ r) :
    ‖psi β (-(β + c))‖ ≤ 2 * r := by
  have h0 : 0 ≤ r := (norm_nonneg _).trans hβ
  have h1 : ‖-(β + c)‖ ≤ 2 * r := by rw [norm_neg]; exact (norm_add_le _ _).trans (by linarith only [hβ, hc])
  have h2 := norm_psi_sub_sub_le (hβ.trans (by linarith only [hr])) (h1.trans (by linarith only [hr]))
  have h3 : ‖-(β + c)‖ * ‖β‖ ≤ 2 * r * (1 / 1024) := mul_le_mul h1 (hβ.trans hr) (norm_nonneg _) (by positivity)
  have e : psi β (-(β + c)) = (psi β (-(β + c)) - β - -(β + c)) - c := by abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith only [h2, h3, hc, h0]

/-- **`eq:omega-bounds`**: at arguments of norms at most `r` whose differences are at most `d`, the values of `Ω` differ
by at most `2^{11}rd`. -/
theorem norm_omega_sub_le {α β c α' β' c' : Mat} {r d : ℝ} (hr : r ≤ 1 / 1024) (hα : ‖α‖ ≤ r) (hβ : ‖β‖ ≤ r)
    (hc : ‖c‖ ≤ r) (hα' : ‖α'‖ ≤ r) (hβ' : ‖β'‖ ≤ r) (hc' : ‖c'‖ ≤ r) (dα : ‖α' - α‖ ≤ d) (dβ : ‖β' - β‖ ≤ d)
    (dc : ‖c' - c‖ ≤ d) : ‖omega α' β' c' - omega α β c‖ ≤ 2 ^ 11 * r * d := by
  have h0 : 0 ≤ r := (norm_nonneg _).trans hβ
  have hd : 0 ≤ d := (norm_nonneg _).trans dβ
  have n1 : ‖-(β + c)‖ ≤ 2 * r := by rw [norm_neg]; exact (norm_add_le _ _).trans (by linarith only [hβ, hc])
  have n1' : ‖-(β' + c')‖ ≤ 2 * r := by rw [norm_neg]; exact (norm_add_le _ _).trans (by linarith only [hβ', hc'])
  have hs : ∀ {t : ℝ}, t ≤ r → t ≤ 1 / 32 := fun h => h.trans (by linarith only [hr])
  have hs2 : ∀ {t : ℝ}, t ≤ 2 * r → t ≤ 1 / 32 := fun h => h.trans (by linarith only [hr])
  set u := psi β (-(β + c)) with hu
  set u' := psi β' (-(β' + c')) with hu'
  have nu : ‖u‖ ≤ 2 * r := norm_inner_le hr hβ hc
  have nu' : ‖u'‖ ≤ 2 * r := norm_inner_le hr hβ' hc'
  -- the inner increment
  have h1 := psi_lipschitz (hs hβ) (hs2 n1) (hs hβ') (hs2 n1')
  have d1 : ‖-(β' + c') - -(β + c)‖ ≤ 2 * d := by
    have e : -(β' + c') - -(β + c) = -((β' - β) + (c' - c)) := by abel
    rw [e, norm_neg]; exact (norm_add_le _ _).trans (by linarith only [dβ, dc])
  have m1 : ‖-(β' + c')‖ * ‖β' - β‖ ≤ 2 * r * d := mul_le_mul n1' dβ (norm_nonneg _) (by positivity)
  have m2 : ‖β‖ * ‖-(β' + c') - -(β + c)‖ ≤ r * (2 * d) := mul_le_mul hβ d1 (norm_nonneg _) h0
  have rd : r * d ≤ 1 / 1024 * d := mul_le_mul_of_nonneg_right hr hd
  have h2 : ‖u' - u + (c' - c)‖ ≤ 1024 * (r * d) := by
    have e : u' - u + (c' - c) = u' - u - (β' - β) - (-(β' + c') - -(β + c)) := by abel
    rw [e]; linarith only [h1, m1, m2]
  have du : ‖u' - u‖ ≤ 2 * d := by
    have e : u' - u = (u' - u + (c' - c)) - (c' - c) := by abel
    rw [e]; exact (norm_sub_le _ _).trans (by linarith only [h2, rd, dc])
  -- the outer increment
  have h3 := psi_lipschitz (hs hα) (hs2 nu) (hs hα') (hs2 nu')
  have m3 : ‖u'‖ * ‖α' - α‖ ≤ 2 * r * d := mul_le_mul nu' dα (norm_nonneg _) (by positivity)
  have m4 : ‖α‖ * ‖u' - u‖ ≤ r * (2 * d) := mul_le_mul hα du (norm_nonneg _) h0
  have e : omega α' β' c' - omega α β c = (psi α' u' - psi α u - (α' - α) - (u' - u)) + (u' - u + (c' - c)) := by
    unfold omega; rw [← hu, ← hu']; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith only [h2, h3, m3, m4]

lemma omega_zero : omega (0 : Mat) 0 0 = 0 := by simp only [omega, add_zero, neg_zero, psi_zero_zero, sub_zero]

theorem norm_omega_le {α β c : Mat} {r : ℝ} (hr : r ≤ 1 / 1024) (hα : ‖α‖ ≤ r) (hβ : ‖β‖ ≤ r) (hc : ‖c‖ ≤ r) :
    ‖omega α β c‖ ≤ 2 ^ 11 * r ^ 2 := by
  have h0 : ‖(0 : Mat)‖ ≤ r := by rw [norm_zero]; exact (norm_nonneg _).trans hα
  have h := norm_omega_sub_le (d := r) hr h0 h0 h0 hα hβ hc (by rwa [sub_zero]) (by rwa [sub_zero]) (by rwa [sub_zero])
  rw [omega_zero, sub_zero] at h
  exact h.trans_eq (by ring)

/-- `e^{i(α - c + Ω)} = e^{iα}e^{iβ}e^{-i(β + c)}`. -/
theorem exp_omega {α β c : Mat} {r : ℝ} (hr : r ≤ 1 / 1024) (hα : ‖α‖ ≤ r) (hβ : ‖β‖ ≤ r) (hc : ‖c‖ ≤ r) :
    expU (Complex.I • (α - c + omega α β c)) =
      expU (Complex.I • α) * expU (Complex.I • β) * (expU (Complex.I • (β + c)))⁻¹ := by
  have hl := log_two_gt_eighth
  have n1 : ‖-(β + c)‖ ≤ 2 * r := by rw [norm_neg]; exact (norm_add_le _ _).trans (by linarith only [hβ, hc])
  have nu := norm_inner_le hr hβ hc
  have e : α - c + omega α β c = psi α (psi β (-(β + c))) := by unfold omega; abel
  ext1
  rw [e, Units.val_mul, Units.val_mul, expU_inv, expU_val, expU_val, expU_val, expU_val,
    exp_I_psi (by linarith only [hl, hα, nu, hr]), exp_I_psi (by linarith only [hl, hβ, n1, hr]), smul_neg, mul_assoc]

end Omega

/-! ### The quintuples -/

section Finer

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The form `𝐁₀ + c₀` with `c₀ = 𝐀(b_·)`. -/
def Quint.hatB (Q : Quint N (SequenceAverages.N0 S)) (x₀ : Site (SequenceAverages.N0 S)) :
    Form1 N (SequenceAverages.N0 S) := fun ν x => Q.B ν x + Q.A ν x₀

/-- The form `𝔄̂`: the field without its constants, with the correction `Ω/a₀`. -/
def Quint.hatA (Q : Quint N (SequenceAverages.N0 S)) (x₀ : Site (SequenceAverages.N0 S)) :
    Form1 N (SequenceAverages.N0 S) := fun ν x =>
  (Q.A ν x - Q.A ν x₀) + (aC S)⁻¹ • omega (aC S • Q.A ν x) (aC S • Q.B ν x) (aC S • Q.A ν x₀)

/-- The last entry of the quintuple `P̂`, `eq:finer-rest`. -/
def Quint.hatp {G : GaugeGroup N} (hG : G.LieInput) (Q : Quint N (SequenceAverages.N0 S))
    (x₀ : Site (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) := fun μ x =>
  Q.p μ x + (current (aC S) hG (expMul (aC S) (Q.hatB x₀) 1) μ x - current (aC S) hG (Q.base (aC S)) μ x) +
    (D0 (aC S) (Q.base (aC S)) Q.ψ μ x - D0 (aC S) (expMul (aC S) (Q.hatB x₀) 1) Q.ψ μ x)

/-- The constants `C_ν = 𝐀(b_ν) + 𝐁₀(b_ν)`. -/
def Quint.cst (Q : Quint N (SequenceAverages.N0 S)) (x₀ : Site (SequenceAverages.N0 S)) (ν : Fin 4) :
    Matrix (Fin N) (Fin N) ℂ := Q.A ν x₀ + Q.B ν x₀

/-- The gauge transformation `g` of the quintuple `Q`. -/
def Quint.fg (Q : Quint N (SequenceAverages.N0 S)) (x₀ : Site (SequenceAverages.N0 S))
    (crd : Site (SequenceAverages.N0 S) → Fin 4 → ℤ) : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  linGauge (a0 S) (Q.cst x₀) crd

/-- The form `𝐆` with `e^{ia₀𝐆(b)} = g(b₋)g(b₊)⁻¹`. -/
def Quint.fG (Q : Quint N (SequenceAverages.N0 S)) (x₀ : Site (SequenceAverages.N0 S))
    (crd : Site (SequenceAverages.N0 S) → Fin 4 → ℤ) : Form1 N (SequenceAverages.N0 S) :=
  gaugedForm (a0 S) (Q.cst x₀) crd fun ν _ => -Q.cst x₀ ν

open Classical in
/-- **The quintuple `P₁`**, `(Ad_g𝔄̂, 𝐁̂^g, Ad_gK₀, Ad_gψ₀, Ad_gp̂ + (D^*_{id^g} - ∂^*)Ad_gK₀)`, cut to the bonds, the
plaquettes, the sites, and the interior bonds of `X`. -/
def Quint.fin {G : GaugeGroup N} (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) (Q : Quint N (SequenceAverages.N0 S))
    (x₀ : Site (SequenceAverages.N0 S)) (crd : Site (SequenceAverages.N0 S) → Fin 4 → ℤ) :
    Quint N (SequenceAverages.N0 S) where
  A ν x := if x ∈ bondsOf (fineSet S X) ν then Ad (Q.fg x₀ crd x) (Q.hatA x₀ ν x) else 0
  B ν x := if x ∈ bondsOf (fineSet S X) ν then
    gaugedForm (a0 S) (Q.cst x₀) crd (fun ν x => Q.B ν x - Q.B ν x₀) ν x else 0
  K μ ν x := if PlaqIn (fineSet S X) μ ν x then Ad (Q.fg x₀ crd x) (Q.K μ ν x) else 0
  ψ x := if x ∈ fineSet S X then Ad (Q.fg x₀ crd x) (Q.ψ x) else 0
  p μ x := if IsInteriorBond S (fineSet S X) μ x then Ad (Q.fg x₀ crd x) (Q.hatp hG x₀ μ x) +
    (Ds2 (aC S) (expMul (aC S) (Q.fG x₀ crd) 1) (AdF2 (Q.fg x₀ crd) Q.K) μ x -
      Ds2 (aC S) 1 (AdF2 (Q.fg x₀ crd) Q.K) μ x) else 0

/-- **The hypotheses of the step**: the coordinates of the sites of `X` about `x₀`, the smallness of the constants. -/
structure Quint.Near (Q : Quint N (SequenceAverages.N0 S)) (X : Set (Tor (ellT S.L S.mT)))
    (x₀ : Site (SequenceAverages.N0 S)) (crd : Site (SequenceAverages.N0 S) → Fin 4 → ℤ) (D : ℝ) : Prop where
  chart : LinChart (fineSet S X) x₀ crd D
  base : ∀ ν, x₀ ∈ bondsOf (fineSet S X) ν
  small : ∀ x ∈ fineSet S X, ‖linExp (a0 S) (Q.cst x₀) crd x‖ ≤ 1 / 256
  smallA : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, a0 S * ‖Q.A ν x‖ ≤ 1 / 1024
  smallB : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, a0 S * ‖Q.B ν x‖ ≤ 1 / 1024

variable {G : GaugeGroup N} {hG : G.LieInput} {X : Set (Tor (ellT S.L S.mT))} {Q : Quint N (SequenceAverages.N0 S)}
  {x₀ : Site (SequenceAverages.N0 S)} {crd : Site (SequenceAverages.N0 S) → Fin 4 → ℤ} {D : ℝ}

omit [NeZero N] in
lemma norm_aC_smul (Y : Mat) : ‖aC S • Y‖ = a0 S * ‖Y‖ := norm_real_smul (a0_pos S).le Y

omit [NeZero N] in
lemma expMul_aC (A : Form1 N (SequenceAverages.N0 S)) (U : Config N (SequenceAverages.N0 S)) (ν : Fin 4) (x : Fine) :
    expMul (aC S) A U ν x = expU (Complex.I • (aC S • A ν x)) * U ν x := by
  show expU ((Complex.I * aC S) • A ν x) * U ν x = _
  rw [mul_smul]

lemma Quint.Near.smallC (h : Q.Near X x₀ crd D) (ν : Fin 4) : a0 S * ‖Q.cst x₀ ν‖ ≤ 1 / 512 := by
  have h1 := mul_le_mul_of_nonneg_left (norm_add_le (Q.A ν x₀) (Q.B ν x₀)) (a0_pos S).le
  have h2 := h.smallA ν x₀ (h.base ν)
  have h3 := h.smallB ν x₀ (h.base ν)
  show a0 S * ‖Q.A ν x₀ + Q.B ν x₀‖ ≤ _
  linarith only [h1, h2, h3]

/-- `e^{ia₀𝔄̂}e^{ia₀(𝐁₀ + c₀)} = e^{ia₀𝐀}e^{ia₀𝐁₀}` on the bonds of `X`. -/
theorem Quint.expMul_hat (h : Q.Near X x₀ crd D) {ν : Fin 4} {x : Fine} (hx : x ∈ bondsOf (fineSet S X) ν) :
    expMul (aC S) (Q.hatA x₀) (expMul (aC S) (Q.hatB x₀) 1) ν x = Q.cfg (aC S) ν x := by
  have ha : aC S ≠ 0 := by
    have : ((a0 S : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (a0_pos S).ne'
    exact this
  have e1 : aC S • Q.hatA x₀ ν x = aC S • Q.A ν x - aC S • Q.A ν x₀ +
      omega (aC S • Q.A ν x) (aC S • Q.B ν x) (aC S • Q.A ν x₀) := by
    rw [Quint.hatA, smul_add, smul_inv_smul₀ ha, smul_sub]
  have e2 : aC S • Q.hatB x₀ ν x = aC S • Q.B ν x + aC S • Q.A ν x₀ := smul_add _ _ _
  have h1 := exp_omega (α := aC S • Q.A ν x) (β := aC S • Q.B ν x) (c := aC S • Q.A ν x₀) (le_refl (1 / 1024 : ℝ))
    (by rw [norm_aC_smul]; exact h.smallA ν x hx) (by rw [norm_aC_smul]; exact h.smallB ν x hx)
    (by rw [norm_aC_smul]; exact h.smallA ν x₀ (h.base ν))
  rw [expMul_aC, expMul_aC, Quint.cfg, Quint.base, expMul_aC, expMul_aC, e1, e2, h1]
  show _ * _ * _⁻¹ * (_ * (1 : GLN)) = _ * (_ * (1 : GLN))
  rw [mul_one, mul_one, inv_mul_cancel_right]

/-- **The configuration `e^{ia₀𝐁₁}`** is the transform of `e^{ia₀(𝐁₀ + c₀)}` on the bonds of `X`. -/
theorem Quint.fin_base (h : Q.Near X x₀ crd D) {ν : Fin 4} {x : Fine} (hx : x ∈ bondsOf (fineSet S X) ν) :
    (Q.fin hG X x₀ crd).base (aC S) ν x = (expMul (aC S) (Q.hatB x₀) 1).gauge (Q.fg x₀ crd) ν x := by
  have h2 := h.smallB ν x hx
  have h3 := h.smallB ν x₀ (h.base ν)
  have h1 := expU_gaugedForm (a0_pos S) h.chart (C := Q.cst x₀) (b' := fun ν x => Q.B ν x - Q.B ν x₀) hx
    ((h.small x hx.1).trans (by norm_num)) ((h.smallC ν).trans (by norm_num))
    ((mul_le_mul_of_nonneg_left (norm_sub_le _ _) (a0_pos S).le).trans (by linarith only [h2, h3]))
  have e1 : (Q.fin hG X x₀ crd).B ν x = gaugedForm (a0 S) (Q.cst x₀) crd (fun ν x => Q.B ν x - Q.B ν x₀) ν x :=
    ite_eq_left hx
  have e2 : Q.cst x₀ ν + (Q.B ν x - Q.B ν x₀) = Q.hatB x₀ ν x := by unfold Quint.cst Quint.hatB; abel
  show expU ((Complex.I * aC S) • (Q.fin hG X x₀ crd).B ν x) * 1 =
    Q.fg x₀ crd x * (expU ((Complex.I * aC S) • Q.hatB x₀ ν x) * 1) * (Q.fg x₀ crd (x + unit _ ν))⁻¹
  rw [mul_one, mul_one, e1, ← e2]
  exact h1

/-- **The configuration of the pair of `P₁`** is the transform by `g` of that of the pair of `Q` on the bonds of `X`. -/
theorem Quint.fin_cfg (h : Q.Near X x₀ crd D) {ν : Fin 4} {x : Fine} (hx : x ∈ bondsOf (fineSet S X) ν) :
    (Q.fin hG X x₀ crd).cfg (aC S) ν x = (Q.cfg (aC S)).gauge (Q.fg x₀ crd) ν x := by
  have e1 : (Q.fin hG X x₀ crd).A ν x = Ad (Q.fg x₀ crd x) (Q.hatA x₀ ν x) := ite_eq_left hx
  show expU ((Complex.I * aC S) • (Q.fin hG X x₀ crd).A ν x) * (Q.fin hG X x₀ crd).base (aC S) ν x =
    Q.fg x₀ crd x * Q.cfg (aC S) ν x * (Q.fg x₀ crd (x + unit _ ν))⁻¹
  rw [Quint.fin_base h hx, e1, ← Quint.expMul_hat h hx, ← Ad_smul, ← expU_conj]
  show _ * _ * _⁻¹ * (_ * _ * _) = _ * (_ * _) * _
  group

/-- `e^{ia₀𝐆(b)} = g(b₋)g(b₊)⁻¹` on the bonds of `X`. -/
theorem Quint.expMul_fG (h : Q.Near X x₀ crd D) {ν : Fin 4} {x : Fine} (hx : x ∈ bondsOf (fineSet S X) ν) :
    expMul (aC S) (Q.fG x₀ crd) 1 ν x = (1 : Config N (SequenceAverages.N0 S)).gauge (Q.fg x₀ crd) ν x := by
  have h1 := expU_gaugedForm (a0_pos S) h.chart (C := Q.cst x₀) (b' := fun ν _ => -Q.cst x₀ ν) hx
    ((h.small _ hx.1).trans (by norm_num)) ((h.smallC ν).trans (by norm_num))
    (by rw [norm_neg]; exact (h.smallC ν).trans (by norm_num))
  have e2 : expU ((Complex.I * ((a0 S : ℝ) : ℂ)) • (Q.cst x₀ ν + -Q.cst x₀ ν)) = 1 := by
    rw [add_neg_cancel, smul_zero]
    exact Units.ext (by rw [expU_val, exp_zero, Units.val_one])
  rw [e2] at h1
  show expU ((Complex.I * aC S) • Q.fG x₀ crd ν x) * 1 = _
  rw [mul_one]
  exact h1

/-- The exponents of `g` have values in `𝔤^c`. -/
theorem Quint.fg_mem (hA : ∀ ν x, Q.A ν x ∈ G.lieC) (hB : ∀ ν x, Q.B ν x ∈ G.lieC) (hG : G.LieInput) (x : Fine) :
    linExp (a0 S) (Q.cst x₀) crd x ∈ G.lieC :=
  (G.lieCSubmodule hG).sum_mem fun ν _ => (G.lieCSubmodule hG).smul_mem _
    ((G.lieCSubmodule hG).add_mem (hA ν x₀) (hB ν x₀))

omit [NeZero N] in
lemma Ds2_congr_stencil {n : ℕ} [NeZero n] {a : ℂ} {U U' : Config N n} {K K' : Form2 N n} {μ : Fin 4} {x : Site n}
    (hU : ∀ ν, ν ≠ μ → U ν (x - unit n ν) = U' ν (x - unit n ν))
    (hK : ∀ ν, ν ≠ μ → K ν μ x = K' ν μ x ∧ K ν μ (x - unit n ν) = K' ν μ (x - unit n ν)) :
    Ds2 a U K μ x = Ds2 a U' K' μ x := by
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs with hν
  · obtain ⟨h1, h2⟩ := hK ν hν
    have h3 : U.val ⟨x, ν, false⟩ = U'.val ⟨x, ν, false⟩ := congrArg (·⁻¹) (hU ν hν)
    rw [Dbw, Dbw, h1, h2, h3]
  · rfl

/-- The current at an interior bond of `W` reads the configuration on the bonds of `W`. -/
theorem current_congr_interior (hG : G.LieInput) {W : Set Fine} {U U' : Config N (SequenceAverages.N0 S)}
    (hU : ∀ ν, ∀ x ∈ bondsOf W ν, U ν x = U' ν x) {μ : Fin 4} {x : Fine} (hx : IsInteriorBond S W μ x) :
    current (aC S) hG U μ x = current (aC S) hG U' μ x := by
  have hp : ∀ ν y, PlaqIn W μ ν y → plaq U ν μ y = plaq U' ν μ y := fun ν y hy => by
    obtain ⟨y1, y2, y3, y4⟩ := hy
    have e : y + unit _ ν + unit _ μ = y + unit _ μ + unit _ ν := by abel
    rw [plaq_eq, plaq_eq, hU ν y ⟨y1, y3⟩, hU μ _ ⟨y3, by rw [e]; exact y4⟩, hU ν _ ⟨y2, y4⟩, hU μ y ⟨y1, y2⟩]
  refine current_congr (aC S) hG fun ν hν => ⟨hp ν x (hx.2 ν hν).1, hp ν _ (hx.2 ν hν).2, ?_⟩
  obtain ⟨y1, -, y3, -⟩ := (hx.2 ν hν).2
  exact hU ν _ ⟨y1, y3⟩

/-- **The second entry of the pair of `P₁`** is the transform by `g` of that of the pair of `Q` at the interior bonds of
`X`. -/
theorem Quint.fin_second (h : Q.Near X x₀ crd D) (hA : ∀ ν x, Q.A ν x ∈ G.lieC) (hB : ∀ ν x, Q.B ν x ∈ G.lieC)
    {μ : Fin 4} {x : Fine} (hx : IsInteriorBond S (fineSet S X) μ x) :
    (Q.fin hG X x₀ crd).second (aC S) hG μ x = Ad (Q.fg x₀ crd x) (Q.second (aC S) hG μ x) := by
  set g := Q.fg x₀ crd with hgd
  set Uh := expMul (aC S) (Q.hatB x₀) 1 with hUh
  have hstab : ∀ y, g y ∈ G.lieCStabilizer := fun y => by
    have h1 := Quint.fg_mem (x₀ := x₀) (crd := crd) hA hB hG y
    refine GaugeGroup.complexified_le_lieCStabilizer hG ?_
    have h2 := expMul_mem hG (U := (1 : Config N (SequenceAverages.N0 S))) (fun _ _ => G.complexified.one_mem)
      (A := fun _ _ => (aC S)⁻¹ • linExp (a0 S) (Q.cst x₀) crd y)
      (fun _ _ => (G.lieCSubmodule hG).smul_mem _ h1) (a := aC S) 0 y
    have ha : aC S ≠ 0 := by
      have : ((a0 S : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (a0_pos S).ne'
      exact this
    rw [expMul_aC, smul_inv_smul₀ ha] at h2
    have e : expU (Complex.I • linExp (a0 S) (Q.cst x₀) crd y) * (1 : Config N (SequenceAverages.N0 S)) 0 y = g y :=
      mul_one _
    rwa [e] at h2
  -- the currents
  have c1 : current (aC S) hG ((Q.fin hG X x₀ crd).cfg (aC S)) μ x = Ad (g x) (current (aC S) hG (Q.cfg (aC S)) μ x) := by
    rw [current_congr_interior hG (fun ν y hy => Quint.fin_cfg (hG := hG) h hy) hx,
      current_gauge_of_mem_lieCStabilizer (aC S) hG _ hstab]
    rfl
  have c2 : current (aC S) hG ((Q.fin hG X x₀ crd).base (aC S)) μ x = Ad (g x) (current (aC S) hG Uh μ x) := by
    rw [current_congr_interior hG (fun ν y hy => Quint.fin_base (hG := hG) h hy) hx,
      current_gauge_of_mem_lieCStabilizer (aC S) hG _ hstab]
    rfl
  -- the gradient of `ψ`
  have c3 : D0 (aC S) ((Q.fin hG X x₀ crd).base (aC S)) (Q.fin hG X x₀ crd).ψ μ x =
      Ad (g x) (D0 (aC S) Uh Q.ψ μ x) := by
    have e1 : (Q.fin hG X x₀ crd).ψ x = Ad (g x) (Q.ψ x) := ite_eq_left hx.1.1
    have e2 : (Q.fin hG X x₀ crd).ψ (x + unit _ μ) = Ad (g (x + unit _ μ)) (Q.ψ (x + unit _ μ)) := ite_eq_left hx.1.2
    have e3 := congrFun (Dfw_gauge (aC S) Uh g μ Q.ψ) x
    rw [D0, Dfw, e1, e2, Quint.fin_base h hx.1]
    exact e3
  -- the divergence of `K`
  have hpl : ∀ ν, ν ≠ μ → PlaqIn (fineSet S X) ν μ x ∧ PlaqIn (fineSet S X) ν μ (x - unit _ ν) := fun ν hν => by
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := hx.2 ν hν
    exact ⟨⟨a1, a3, a2, by rwa [add_right_comm]⟩, ⟨b1, b3, b2, by rwa [add_right_comm]⟩⟩
  have hK1 : ∀ U, Ds2 (aC S) U (Q.fin hG X x₀ crd).K μ x = Ds2 (aC S) U (AdF2 g Q.K) μ x := fun U =>
    Ds2_congr_stencil (fun _ _ => rfl) fun ν hν => ⟨ite_eq_left (hpl ν hν).1, ite_eq_left (hpl ν hν).2⟩
  have c4 : Ds2 (aC S) (expMul (aC S) (Q.fG x₀ crd) 1) (AdF2 g Q.K) μ x = Ad (g x) (Ds2 (aC S) 1 Q.K μ x) := by
    have e1 : Ds2 (aC S) (expMul (aC S) (Q.fG x₀ crd) 1) (AdF2 g Q.K) μ x =
        Ds2 (aC S) ((1 : Config N (SequenceAverages.N0 S)).gauge g) (AdF2 g Q.K) μ x := by
      refine Ds2_congr_stencil (fun ν hν => ?_) fun ν hν => ⟨rfl, rfl⟩
      obtain ⟨b1, -, b3, -⟩ := (hx.2 ν hν).2
      exact Quint.expMul_fG h ⟨b1, b3⟩
    rw [e1, Ds2_gauge]
    rfl
  have e5 : (Q.fin hG X x₀ crd).p μ x = Ad (g x) (Q.hatp hG x₀ μ x) +
      (Ds2 (aC S) (expMul (aC S) (Q.fG x₀ crd) 1) (AdF2 g Q.K) μ x - Ds2 (aC S) 1 (AdF2 g Q.K) μ x) := ite_eq_left hx
  rw [Quint.second, e5, hK1, c1, c2, c3, c4, Quint.second, Quint.hatp]
  simp only [Ad_add, Ad_sub]
  rw [← hUh]
  abel

end Finer

end CoreLean.WilsonLoop

end
