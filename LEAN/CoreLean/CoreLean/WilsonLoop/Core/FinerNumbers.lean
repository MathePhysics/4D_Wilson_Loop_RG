module

public import CoreLean.WilsonLoop.Core.FinerGauge

/-!
# The numbers of the transformed quintuple

The estimates in the proof of `prop:finer-second-order` (Core, `BALABAN_CORE.tex`): with `M = δ_Z(s₂ + s₁²)` the numbers
of the quintuple `P₁` of `Quint.fin` are at most `2^{14}M`, `2^{16}M`, `2^{30}√N M`, and `3M`.

* `BoxGeom`: the coordinates and the chains of bonds of the statement.
* `Quint.Num`: the hypotheses `eq:finer-hypothesis`; `Quint.Num.near`.
* `Quint.Num.fin_A`, `fin_ψ`, `fin_B`, `fin_K`, `fin_p`: the numbers.
-/

@[expose] public section

open Set NormedSpace
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational PairConcrete
  LatticePaths GaugeGroup RelativeAverage

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **The geometry of `Z`** in `prop:finer-second-order`: coordinates about `x₀`, whose four positive bonds are bonds of
`Z`, and for every positive bond of `Z` of a direction `ν` a chain of at most `δL^j` translations by bonds from the bond
`b_ν` at `x₀`, through bonds of `Z` of this direction. -/
structure BoxGeom (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (δ : ℝ) (x₀ : Site (SequenceAverages.N0 S))
    (crd : Site (SequenceAverages.N0 S) → Fin 4 → ℤ) : Prop where
  one_le : 1 ≤ δ
  chart : LinChart (fineSet S X) x₀ crd (δ * (S.L : ℝ) ^ j)
  base : ∀ ν, x₀ ∈ bondsOf (fineSet S X) ν
  chain : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, ∃ γ : List (Bond (SequenceAverages.N0 S)), Transports.IsPath x₀ γ ∧
    Transports.pend x₀ γ = x ∧ LadderIn (fineSet S X) (unit _ ν) γ ∧ (γ.length : ℝ) ≤ δ * (S.L : ℝ) ^ j

/-- **The hypotheses on the forms** (`prop:finer-second-order`, `eq:finer-hypothesis`): the suprema of the `1`-forms are at
most `s₁` and all the other numbers at most `s₂`, at scale `j` with the trivial gauge field. -/
structure Quint.Num (Q : Quint N (SequenceAverages.N0 S)) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (β s₁ s₂ : ℝ) :
    Prop where
  A_sup : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, sp S.L S.k j * ‖Q.A ν x‖ ≤ s₁
  A_grad : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → sp S.L S.k j ^ 2 * ‖dF S Q.A μ ν x‖ ≤ s₂
  A_holder : ∀ μ ν, HolderF S X j β (squareOffsets μ ν) (squareOffsets_nonempty μ ν) (dF S Q.A μ ν)
    (s₂ / sp S.L S.k j ^ 2)
  B_sup : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, sp S.L S.k j * ‖Q.B ν x‖ ≤ s₁
  B_grad : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → sp S.L S.k j ^ 2 * ‖dF S Q.B μ ν x‖ ≤ s₂
  K : Flat2 S X j β s₂ Q.K
  ψ : Flat0 S X j β s₂ Q.ψ
  p : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → sp S.L S.k j ^ 3 * ‖Q.p μ x‖ ≤ s₂

variable {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {β : ℝ}

omit [NeZero N] in
lemma sp_eq : sp S.L S.k j = a0 S * (S.L : ℝ) ^ j := by simp only [sp, a0]; ring

omit [NeZero N] in
lemma one_le_Lj : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)

omit [NeZero N] in
/-- The numbers of a `1`-form read it on the bonds of `X`. -/
theorem Flat1.congr (hj : j ≤ S.k) {h : ℝ} {A A' : Form1 N (SequenceAverages.N0 S)}
    (e : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, A' ν x = A ν x) (hA : Flat1 S X j β h A) : Flat1 S X j β h A' := by
  have hd : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → dF S A' μ ν x = dF S A μ ν x := fun μ ν x hx => by
    rw [dF, dF, e ν x ⟨hx.1, hx.2.2.1⟩, e ν _ ⟨hx.2.1, hx.2.2.2⟩]
  refine ⟨fun ν x hx => by rw [e ν x hx]; exact hA.sup ν x hx, fun μ ν x hx => by rw [hd μ ν x hx]; exact hA.grad μ ν x hx,
    fun μ ν x x' hb hne hdd => ?_⟩
  obtain ⟨h1, h2⟩ := plaqIn_of_box hj hb hdd
  rw [hd μ ν x h1, hd μ ν x' h2]
  exact hA.holder μ ν x x' hb hne hdd

omit [NeZero N] in
theorem Flat0.congr (hj : j ≤ S.k) {h : ℝ} {ψ ψ' : Form0 N (SequenceAverages.N0 S)} (e : ∀ x ∈ fineSet S X, ψ' x = ψ x)
    (hψ : Flat0 S X j β h ψ) : Flat0 S X j β h ψ' := by
  refine ⟨fun x hx => by rw [e x hx]; exact hψ.sup x hx, fun x x' hb hne hdd => ?_⟩
  have h1 := mem_of_box hj siteOffsets_nonempty (o := 0) (by simp [siteOffsets]) hb hdd
  rw [cast_zero_offset, cast_zero_offset] at h1
  rw [e x h1.1, e x' h1.2]
  exact hψ.holder x x' hb hne hdd

omit [NeZero N] in
theorem Flat2.congr (hj : j ≤ S.k) {h : ℝ} {K K' : Form2 N (SequenceAverages.N0 S)}
    (e : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → K' μ ν x = K μ ν x) (hK : Flat2 S X j β h K) : Flat2 S X j β h K' := by
  refine ⟨fun μ ν x hμν hx => by rw [e μ ν x hx]; exact hK.sup μ ν x hμν hx, fun μ ν hμν x x' hb hne hdd => ?_⟩
  obtain ⟨h1, h2⟩ := plaqIn_of_box hj hb hdd
  rw [e μ ν x h1, e μ ν x' h2]
  exact hK.holder μ ν hμν x x' hb hne hdd

omit [NeZero N] in
theorem Flat1.mono {h h' : ℝ} (hh : h ≤ h') {A : Form1 N (SequenceAverages.N0 S)} (hA : Flat1 S X j β h A) :
    Flat1 S X j β h' A :=
  ⟨fun ν x hx => (hA.sup ν x hx).trans hh, fun μ ν x hx => (hA.grad μ ν x hx).trans hh, fun μ ν x x' hb hne hd =>
    (hA.holder μ ν x x' hb hne hd).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh (sq_nonneg _))
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) _))⟩

section Numbers

variable {Q : Quint N (SequenceAverages.N0 S)} {x₀ : Site (SequenceAverages.N0 S)}
  {crd : Site (SequenceAverages.N0 S) → Fin 4 → ℤ} {δ s₁ s₂ : ℝ}

omit [NeZero N] in
/-- The value of a form on a bond differs from its value on the bond of the same direction at `x₀` by at most `δ` times
its first differences. -/
theorem BoxGeom.norm_sub_le (hg : BoxGeom S X j δ x₀ crd) {A : Form1 N (SequenceAverages.N0 S)} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → sp S.L S.k j ^ 2 * ‖dF S A μ ν x‖ ≤ s) {ν : Fin 4} {x : Fine}
    (hx : x ∈ bondsOf (fineSet S X) ν) : sp S.L S.k j * ‖A ν x - A ν x₀‖ ≤ δ * s := by
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := zero_lt_one.trans_le one_le_Lj
  obtain ⟨γ, h1, h2, h3, h4⟩ := hg.chain ν x hx
  have h5 := norm_pend_sub_le (W := {y | y ∈ fineSet S X ∧ y + unit _ ν ∈ fineSet S X}) (f := A ν)
    (ℓ := a0 S * (s / sp S.L S.k j ^ 2)) (fun κ y y1 y2 => by
      have h6 := h κ ν y ⟨y1.1, y2.1, y1.2, y2.2⟩
      have e : ‖dF S A κ ν y‖ = (a0 S)⁻¹ * ‖A ν (y + unit _ κ) - A ν y‖ := by
        rw [dF, norm_smul, norm_inv]
        show ‖((a0 S : ℝ) : ℂ)‖⁻¹ * _ = _
        rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
      rw [e, ← le_div_iff₀' (by positivity), inv_mul_le_iff₀ ha] at h6
      exact h6) γ x₀ h1 fun t ht => ⟨⟨(h3 t ht).1, (h3 t ht).2.2.1⟩, ⟨(h3 t ht).2.1, (h3 t ht).2.2.2⟩⟩
  rw [h2] at h5
  have h7 := h5.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  refine (mul_le_mul_of_nonneg_left h7 hsp.le).trans_eq ?_
  rw [sp_eq]; field_simp

/-- The numbers `s₁`, `s₂` and the smallness condition `δ_Zs₁ ≤ 2^{-12}`. -/
structure SmallNum (δ s₁ s₂ : ℝ) : Prop where
  s₂_nonneg : 0 ≤ s₂
  le : s₂ ≤ s₁
  small : δ * s₁ ≤ 1 / 4096

omit [NeZero N] in
lemma Quint.Num.cst_le (hg : BoxGeom S X j δ x₀ crd) (hQ : Q.Num X j β s₁ s₂) (ν : Fin 4) :
    sp S.L S.k j * ‖Q.cst x₀ ν‖ ≤ 2 * s₁ := by
  have h1 := mul_le_mul_of_nonneg_left (norm_add_le (Q.A ν x₀) (Q.B ν x₀)) (Lattices.sp_pos (k := S.k) S.Lpos j).le
  have h2 := hQ.A_sup ν x₀ (hg.base ν)
  have h3 := hQ.B_sup ν x₀ (hg.base ν)
  show sp S.L S.k j * ‖Q.A ν x₀ + Q.B ν x₀‖ ≤ _
  linarith only [h1, h2, h3]

omit [NeZero N] in
lemma SmallNum.bounds (hs : SmallNum δ s₁ s₂) (hδ : 1 ≤ δ) : 0 ≤ s₁ ∧ s₁ ≤ 1 / 4096 ∧ s₁ ≤ δ * s₁ := by
  have h0 := hs.s₂_nonneg.trans hs.le
  have h1 := le_mul_of_one_le_left h0 hδ
  exact ⟨h0, h1.trans hs.small, h1⟩

omit [NeZero N] in
/-- A supremum in the unit `a_j` in the unit `a₀`. -/
lemma a0_mul_le {r s : ℝ} (hr : 0 ≤ r) (h : sp S.L S.k j * r ≤ s) : a0 S * r ≤ s / (S.L : ℝ) ^ j := by
  rw [le_div_iff₀ (zero_lt_one.trans_le one_le_Lj)]
  rw [sp_eq] at h; linarith only [h]

omit [NeZero N] in
lemma div_Lj_le {s : ℝ} (hs : 0 ≤ s) : s / (S.L : ℝ) ^ j ≤ s := div_le_self hs one_le_Lj

omit [NeZero N] in
/-- The hypotheses of the gauge step. -/
theorem Quint.Num.near (hg : BoxGeom S X j δ x₀ crd) (hQ : Q.Num X j β s₁ s₂) (hs : SmallNum δ s₁ s₂) :
    Q.Near X x₀ crd (δ * (S.L : ℝ) ^ j) := by
  obtain ⟨h0, h1, -⟩ := hs.bounds hg.one_le
  refine ⟨hg.chart, hg.base, fun x hx => ?_, fun ν x hx => ?_, fun ν x hx => ?_⟩
  · refine ((linExp_bounds hg.chart (hQ.cst_le hg)).1 x hx).trans ?_
    linarith only [hs.small]
  · exact (a0_mul_le (norm_nonneg _) (hQ.A_sup ν x hx)).trans ((div_Lj_le h0).trans (h1.trans (by norm_num)))
  · exact (a0_mul_le (norm_nonneg _) (hQ.B_sup ν x hx)).trans ((div_Lj_le h0).trans (h1.trans (by norm_num)))

/-- The multiplier `Ad_g`. -/
theorem Quint.Num.mult (hg : BoxGeom S X j δ x₀ crd) (hQ : Q.Num X j β s₁ s₂) (hs : SmallNum δ s₁ s₂) :
    Mult S X j 2 (8 * (2 * s₁)) fun x => AdL (Q.fg x₀ crd x) := by
  obtain ⟨-, h1, -⟩ := hs.bounds hg.one_le
  exact mult_linGauge hg.chart (hQ.cst_le hg) (by linarith only [hs.small]) (by linarith only [h1])

/-- **The number `ν₁` of `P₁`**, the field. -/
theorem Quint.Num.fin_A {G : GaugeGroup N} (hG : G.LieInput) (hj : j ≤ S.k) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hg : BoxGeom S X j δ x₀ crd) (hQ : Q.Num X j β s₁ s₂) (hs : SmallNum δ s₁ s₂) :
    Flat1 S X j β (2 ^ 14 * (δ * (s₂ + s₁ ^ 2))) (Q.fin hG X x₀ crd).A := by
  obtain ⟨h0, h1, -⟩ := hs.bounds hg.one_le
  have hs2 := hs.s₂_nonneg
  have hδ := hg.one_le
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_Lj
  have hL0 : (0 : ℝ) < (S.L : ℝ) ^ j := zero_lt_one.trans_le hL1
  have na : ∀ M : Mat, ‖(aC S)⁻¹ • M‖ = (a0 S)⁻¹ * ‖M‖ := fun M => by
    rw [norm_smul, norm_inv]
    show ‖((a0 S : ℝ) : ℂ)‖⁻¹ * _ = _
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  set r := s₁ / (S.L : ℝ) ^ j with hr
  have hr1 : r ≤ 1 / 1024 := (div_Lj_le h0).trans (h1.trans (by norm_num))
  have hr0 : 0 ≤ r := div_nonneg h0 hL0.le
  have nA : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, ‖aC S • Q.A ν x‖ ≤ r := fun ν x hx => by
    rw [norm_aC_smul]; exact a0_mul_le (norm_nonneg _) (hQ.A_sup ν x hx)
  have nB : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, ‖aC S • Q.B ν x‖ ≤ r := fun ν x hx => by
    rw [norm_aC_smul]; exact a0_mul_le (norm_nonneg _) (hQ.B_sup ν x hx)
  set Ω : Form1 N (SequenceAverages.N0 S) := fun ν x =>
    omega (aC S • Q.A ν x) (aC S • Q.B ν x) (aC S • Q.A ν x₀) with hΩ
  have nΩ : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, ‖Ω ν x‖ ≤ 2 ^ 11 * r ^ 2 := fun ν x hx =>
    norm_omega_le hr1 (nA ν x hx) (nB ν x hx) (nA ν x₀ (hg.base ν))
  -- the first differences of the arguments and of `Ω`
  set d := s₂ / ((S.L : ℝ) ^ j) ^ 2 with hd
  have hd0 : 0 ≤ d := by positivity
  have step : ∀ (F : Form1 N (SequenceAverages.N0 S)), (∀ μ ν x, PlaqIn (fineSet S X) μ ν x →
      sp S.L S.k j ^ 2 * ‖dF S F μ ν x‖ ≤ s₂) → ∀ μ ν x, PlaqIn (fineSet S X) μ ν x →
        ‖aC S • F ν (x + unit _ μ) - aC S • F ν x‖ ≤ d := fun F hF μ ν x hx => by
    have h2 := hF μ ν x hx
    rw [dF, na, sp_eq] at h2
    rw [← smul_sub, norm_aC_smul, hd, le_div_iff₀ (by positivity)]
    refine le_of_eq_of_le ?_ h2
    field_simp
  have dΩ : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → ‖Ω ν (x + unit _ μ) - Ω ν x‖ ≤ 2 ^ 11 * r * d := fun μ ν x hx =>
    norm_omega_sub_le hr1 (nA ν x ⟨hx.1, hx.2.2.1⟩) (nB ν x ⟨hx.1, hx.2.2.1⟩) (nA ν x₀ (hg.base ν))
      (nA ν _ ⟨hx.2.1, hx.2.2.2⟩) (nB ν _ ⟨hx.2.1, hx.2.2.2⟩) (nA ν x₀ (hg.base ν)) (step Q.A hQ.A_grad μ ν x hx)
        (step Q.B hQ.B_grad μ ν x hx) (by rw [sub_self, norm_zero]; exact hd0)
  have edF : ∀ μ ν x, dF S (Q.hatA x₀) μ ν x = dF S Q.A μ ν x + (aC S)⁻¹ • ((aC S)⁻¹ • (Ω ν (x + unit _ μ) - Ω ν x)) :=
    fun μ ν x => by
      show (aC S)⁻¹ • (Q.hatA x₀ ν (x + unit _ μ) - Q.hatA x₀ ν x) = (aC S)⁻¹ • (Q.A ν (x + unit _ μ) - Q.A ν x) + _
      rw [← smul_add]
      congr 1
      rw [smul_sub]
      show Q.A ν (x + unit _ μ) - Q.A ν x₀ + (aC S)⁻¹ • Ω ν (x + unit _ μ) - (Q.A ν x - Q.A ν x₀ + (aC S)⁻¹ • Ω ν x) = _
      abel
  set E := 2 ^ 11 * (s₁ * s₂) / (sp S.L S.k j ^ 2 * (S.L : ℝ) ^ j) with hE
  have hE0 : 0 ≤ E := by positivity
  have nE : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → ‖(aC S)⁻¹ • ((aC S)⁻¹ • (Ω ν (x + unit _ μ) - Ω ν x))‖ ≤ E :=
    fun μ ν x hx => by
      rw [na, na]
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (dΩ μ ν x hx) (inv_nonneg.2 ha.le))
        (inv_nonneg.2 ha.le)
      refine h2.trans_eq ?_
      rw [hE, hr, hd, sp_eq]; field_simp
  set M := δ * (s₂ + s₁ ^ 2) with hM
  have hs11 : s₁ * s₂ ≤ s₁ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hs.le h0
  have hM1 : δ * s₂ + s₁ ^ 2 ≤ M := by
    have := mul_le_mul_of_nonneg_right hδ (sq_nonneg s₁)
    rw [hM]; linarith only [this]
  have hM2 : s₂ + s₁ ^ 2 ≤ M := by
    have := mul_le_mul_of_nonneg_right hδ (add_nonneg hs2 (sq_nonneg s₁))
    rw [hM]; linarith only [this]
  have hsq : 0 ≤ s₁ ^ 2 := sq_nonneg s₁
  have hδs2 : 0 ≤ δ * s₂ := mul_nonneg (zero_le_one.trans hδ) hs2
  have hM0 : 0 ≤ M := (add_nonneg hs2 hsq).trans hM2
  -- the numbers of `𝔄̂`
  have hhat : Flat1 S X j β (2 ^ 12 * M) (Q.hatA x₀) := by
    refine ⟨fun ν x hx => ?_, fun μ ν x hx => ?_, fun μ ν x x' hb hne hdd => ?_⟩
    · have h2 := hg.norm_sub_le hs2 hQ.A_grad hx
      have h3 : sp S.L S.k j * ‖(aC S)⁻¹ • Ω ν x‖ ≤ 2 ^ 11 * s₁ ^ 2 := by
        rw [na, sp_eq]
        have h4 := mul_le_mul_of_nonneg_left (nΩ ν x hx) hL0.le
        have e : a0 S * (S.L : ℝ) ^ j * ((a0 S)⁻¹ * ‖Ω ν x‖) = (S.L : ℝ) ^ j * ‖Ω ν x‖ := by field_simp
        rw [e]
        refine h4.trans ?_
        have e2 : (S.L : ℝ) ^ j * (2 ^ 11 * r ^ 2) = 2 ^ 11 * s₁ ^ 2 / (S.L : ℝ) ^ j := by rw [hr]; field_simp
        rw [e2]; exact div_Lj_le (by positivity)
      have h5 := mul_le_mul_of_nonneg_left (norm_add_le (Q.A ν x - Q.A ν x₀) ((aC S)⁻¹ • Ω ν x)) hsp.le
      show sp S.L S.k j * ‖(Q.A ν x - Q.A ν x₀) + (aC S)⁻¹ • Ω ν x‖ ≤ _
      linarith only [h2, h3, h5, hM1, hM0, hδs2, hsq]
    · rw [edF]
      have h2 := hQ.A_grad μ ν x hx
      have h3 := mul_le_mul_of_nonneg_left (nE μ ν x hx) (sq_nonneg (sp S.L S.k j))
      have e : sp S.L S.k j ^ 2 * E = 2 ^ 11 * (s₁ * s₂) / (S.L : ℝ) ^ j := by rw [hE]; field_simp
      have h4 := div_Lj_le (S := S) (j := j) (s := 2 ^ 11 * (s₁ * s₂)) (by positivity)
      have h5 := mul_le_mul_of_nonneg_left (norm_add_le (dF S Q.A μ ν x)
        ((aC S)⁻¹ • ((aC S)⁻¹ • (Ω ν (x + unit _ μ) - Ω ν x)))) (sq_nonneg (sp S.L S.k j))
      rw [e] at h3
      linarith only [h2, h3, h4, h5, hs11, hM2, hM0, hs2, hsq]
    · obtain ⟨p1, p2⟩ := plaqIn_of_box hj hb hdd
      have h2 := hQ.A_holder μ ν x x' hb hne hdd
      rw [edF, edF]
      have h3 := (norm_sub_le _ _).trans (add_le_add (nE μ ν x' p2) (nE μ ν x p1))
      set t : ℝ := (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j with ht
      have hd1 : (1 : ℝ) ≤ (Blocks.d1 x x' : ℝ) := by exact_mod_cast Transports.d1_pos hne
      have ht0 : 0 < t := div_pos (zero_lt_one.trans_le hd1) hL0
      have ht1 : t ≤ 1 := (div_le_one hL0).2 (by exact_mod_cast hdd)
      have htβ : t ≤ t ^ β := by
        have := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hβ1
        rwa [Real.rpow_one] at this
      have h4 : E ≤ 2 ^ 11 * (s₁ * s₂) / sp S.L S.k j ^ 2 * t ^ β := by
        have e : E = 2 ^ 11 * (s₁ * s₂) / sp S.L S.k j ^ 2 * (1 / (S.L : ℝ) ^ j) := by rw [hE]; field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hd1 hL0.le).trans htβ) (by positivity)
      have e : dF S Q.A μ ν x' + (aC S)⁻¹ • ((aC S)⁻¹ • (Ω ν (x' + unit _ μ) - Ω ν x')) -
          (dF S Q.A μ ν x + (aC S)⁻¹ • ((aC S)⁻¹ • (Ω ν (x + unit _ μ) - Ω ν x))) =
          (dF S Q.A μ ν x' - dF S Q.A μ ν x) + ((aC S)⁻¹ • ((aC S)⁻¹ • (Ω ν (x' + unit _ μ) - Ω ν x')) -
            (aC S)⁻¹ • ((aC S)⁻¹ • (Ω ν (x + unit _ μ) - Ω ν x))) := by abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have hw : 0 ≤ t ^ β / sp S.L S.k j ^ 2 := by positivity
      have h5 : (s₂ + 2 ^ 12 * (s₁ * s₂)) * (t ^ β / sp S.L S.k j ^ 2) ≤ 2 ^ 12 * M * (t ^ β / sp S.L S.k j ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hs11, hM2, hM0, hs2, hsq]) hw
      have e2 : (s₂ + 2 ^ 12 * (s₁ * s₂)) * (t ^ β / sp S.L S.k j ^ 2) =
          s₂ / sp S.L S.k j ^ 2 * t ^ β + 2 * (2 ^ 11 * (s₁ * s₂) / sp S.L S.k j ^ 2 * t ^ β) := by ring
      have e3 : 2 ^ 12 * M / sp S.L S.k j ^ 2 * t ^ β = 2 ^ 12 * M * (t ^ β / sp S.L S.k j ^ 2) := by ring
      rw [e3]
      linarith only [h2, h3, h4, h5, e2]
  have h9 := Flat1.mult hj hβ1 (by norm_num) (by positivity) (by positivity) (hQ.mult hg hs) hhat
  refine Flat1.congr hj (fun ν x hx => ?_) (h9.mono ?_)
  · exact ite_eq_left hx
  · have h10 := mul_le_mul_of_nonneg_right (show 2 + 3 * (8 * (2 * s₁)) ≤ 4 by linarith only [h1])
      (show 0 ≤ 2 ^ 12 * M by positivity)
    exact h10.trans_eq (by ring)

/-- **The number `ν₁` of `P₁`**, the function. -/
theorem Quint.Num.fin_ψ {G : GaugeGroup N} (hG : G.LieInput) (hj : j ≤ S.k) (hβ1 : β ≤ 1)
    (hg : BoxGeom S X j δ x₀ crd) (hQ : Q.Num X j β s₁ s₂) (hs : SmallNum δ s₁ s₂) :
    Flat0 S X j β (3 * s₂) (Q.fin hG X x₀ crd).ψ := by
  obtain ⟨h0, h1, -⟩ := hs.bounds hg.one_le
  have hs2 := hs.s₂_nonneg
  have h9 := Flat0.mult hj hβ1 (by norm_num) (by positivity) hs2 (hQ.mult hg hs) hQ.ψ
  have h10 := mul_le_mul_of_nonneg_right (show 2 + 8 * (2 * s₁) ≤ 3 by linarith only [h1]) hs2
  refine Flat0.congr hj (ψ := fun x => AdL (Q.fg x₀ crd x) (Q.ψ x)) (fun x hx => ite_eq_left hx)
    ⟨fun x hx => (h9.sup x hx).trans h10, fun x x' hb hne hd => (h9.holder x x' hb hne hd).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h10 (sq_nonneg _))
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) _)

/-- **The number `ν₄` of `P₁`.** -/
theorem Quint.Num.fin_K {G : GaugeGroup N} (hG : G.LieInput) (hj : j ≤ S.k) (hβ1 : β ≤ 1)
    (hg : BoxGeom S X j δ x₀ crd) (hQ : Q.Num X j β s₁ s₂) (hs : SmallNum δ s₁ s₂) :
    Flat2 S X j β (3 * s₂) (Q.fin hG X x₀ crd).K := by
  obtain ⟨h0, h1, -⟩ := hs.bounds hg.one_le
  have hs2 := hs.s₂_nonneg
  have h9 := Flat2.mult hj hβ1 (by norm_num) (by positivity) hs2 (hQ.mult hg hs) hQ.K
  have h10 := mul_le_mul_of_nonneg_right (show 2 + 8 * (2 * s₁) ≤ 3 by linarith only [h1]) hs2
  refine Flat2.congr hj (K := fun μ ν x => AdL (Q.fg x₀ crd x) (Q.K μ ν x)) (fun μ ν x hx => ite_eq_left hx)
    ⟨fun μ ν x hμν hx => (h9.sup μ ν x hμν hx).trans h10, fun μ ν hμν x x' hb hne hd =>
      (h9.holder μ ν hμν x x' hb hne hd).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h10 (sq_nonneg _))
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) _)

/-- **The number `ν₂` of `P₁`.** -/
theorem Quint.Num.fin_B {G : GaugeGroup N} (hG : G.LieInput) (hg : BoxGeom S X j δ x₀ crd) (hQ : Q.Num X j β s₁ s₂)
    (hs : SmallNum δ s₁ s₂) : Lip1 S X j (2 ^ 17 * (δ * (s₂ + s₁ ^ 2))) (Q.fin hG X x₀ crd).B := by
  obtain ⟨h0, h1, h1'⟩ := hs.bounds hg.one_le
  have hs2 := hs.s₂_nonneg
  have hδ := hg.one_le
  have hδ0 := zero_le_one.trans hδ
  have hδs : δ * s₂ ≤ δ * s₁ := mul_le_mul_of_nonneg_left hs.le hδ0
  obtain ⟨k1, k2⟩ := norm_gaugedForm_le (X := X) (j := j) hg.chart (hQ.cst_le hg) (by linarith only [hs.small])
    (by linarith only [h1]) (b' := fun ν x => Q.B ν x - Q.B ν x₀) (s := δ * s₂) (s' := s₂)
    (by linarith only [hδs, hs.small]) (fun ν x hx => hg.norm_sub_le hs2 hQ.B_grad hx) fun κ ν x hx => by
      have e : dF S (fun ν x => Q.B ν x - Q.B ν x₀) κ ν x = dF S Q.B κ ν x := by
        simp only [dF, sub_sub_sub_cancel_right]
      rw [e]; exact hQ.B_grad κ ν x hx
  have hsq : 0 ≤ δ * s₁ ^ 2 := by positivity
  have hds : 0 ≤ δ * s₂ := mul_nonneg hδ0 hs2
  have m1 : s₂ ≤ δ * s₂ := le_mul_of_one_le_left hs2 hδ
  have m2 : s₁ ^ 2 ≤ δ * s₁ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hδ
  have m3 : s₁ * (δ * s₂) ≤ δ * s₁ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hδs h0
    linarith only [this]
  have e1 : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, (Q.fin hG X x₀ crd).B ν x =
      gaugedForm (a0 S) (Q.cst x₀) crd (fun ν x => Q.B ν x - Q.B ν x₀) ν x := fun ν x hx => ite_eq_left hx
  refine ⟨fun ν x hx => ?_, fun μ ν x hx => ?_⟩
  · rw [e1 ν x hx]
    refine (k1 ν x hx).trans ?_
    have e : 2 ^ 12 * (δ * (2 * s₁)) * (2 * s₁) = 2 ^ 14 * (δ * s₁ ^ 2) := by ring
    rw [e, mul_add]
    linarith only [hsq, hds]
  · have e2 : dF S (Q.fin hG X x₀ crd).B μ ν x =
        dF S (gaugedForm (a0 S) (Q.cst x₀) crd (fun ν x => Q.B ν x - Q.B ν x₀)) μ ν x := by
      rw [dF, dF, e1 ν x ⟨hx.1, hx.2.2.1⟩, e1 ν _ ⟨hx.2.1, hx.2.2.2⟩]
    rw [e2]
    refine (k2 μ ν x hx).trans ?_
    have e : 2 ^ 13 * (2 * s₁) * (2 * s₁ + δ * s₂) = 2 ^ 15 * s₁ ^ 2 + 2 ^ 14 * (s₁ * (δ * s₂)) := by ring
    rw [e, mul_add]
    linarith only [m1, m2, m3, hsq, hds]

/-- **The number `ν₃` of `P₁`.** -/
theorem Quint.Num.fin_p {G : GaugeGroup N} (hG : G.LieInput) (hg : BoxGeom S X j δ x₀ crd) (hQ : Q.Num X j β s₁ s₂)
    (hs : SmallNum δ s₁ s₂) {μ : Fin 4} {x : Fine} (hx : IsInteriorBond S (fineSet S X) μ x) :
    sp S.L S.k j ^ 3 * ‖(Q.fin hG X x₀ crd).p μ x‖ ≤ 2 ^ 30 * Real.sqrt N * (δ * (s₂ + s₁ ^ 2)) := by
  obtain ⟨h0, h1, h1'⟩ := hs.bounds hg.one_le
  have hs2 := hs.s₂_nonneg
  have hδ := hg.one_le
  have hδ0 := zero_le_one.trans hδ
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hL0 : (0 : ℝ) < (S.L : ℝ) ^ j := zero_lt_one.trans_le one_le_Lj
  have hN1 : (1 : ℝ) ≤ Real.sqrt N :=
    Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  have hnear := hQ.near hg hs
  have hT := hQ.mult hg hs
  have nAd : ∀ y ∈ fineSet S X, ∀ Z : Mat, ‖Ad (Q.fg x₀ crd y) Z‖ ≤ 2 * ‖Z‖ := fun y hy Z =>
    ((AdL (Q.fg x₀ crd y)).le_opNorm Z).trans (mul_le_mul_of_nonneg_right (hT.norm y hy) (norm_nonneg _))
  have hdiv : ∀ {r s : ℝ}, sp S.L S.k j * r ≤ s → r ≤ s / sp S.L S.k j := fun h => (le_div_iff₀' hsp).2 h
  -- the difference of the currents
  have hsmall : a0 S * (s₁ / sp S.L S.k j) ≤ 1 / 4096 := by
    have e : a0 S * (s₁ / sp S.L S.k j) = s₁ / (S.L : ℝ) ^ j := by rw [sp_eq]; field_simp
    rw [e]; exact (div_Lj_le h0).trans h1
  have c1 : ‖current (aC S) hG (expMul (aC S) (Q.hatB x₀) 1) μ x - current (aC S) hG (Q.base (aC S)) μ x‖ ≤
      2 ^ 26 * Real.sqrt N * (s₁ / sp S.L S.k j) *
        (s₂ / sp S.L S.k j ^ 2 + (s₁ / sp S.L S.k j + s₁ / sp S.L S.k j) ^ 2) :=
    norm_current_shift_le hG ha (W := fineSet S X) (B := Q.B) (c := fun ν => Q.A ν x₀) (b := s₁ / sp S.L S.k j)
      (c₀ := s₁ / sp S.L S.k j) (g := s₂ / sp S.L S.k j ^ 2) (fun ν y hy => hdiv (hQ.B_sup ν y hy))
      (fun κ ν y hy => by
        have h2 := hQ.B_grad κ ν y hy
        have e : ‖dF S Q.B κ ν y‖ = (a0 S)⁻¹ * ‖Q.B ν (y + unit _ κ) - Q.B ν y‖ := by
          rw [dF, norm_smul, norm_inv]
          show ‖((a0 S : ℝ) : ℂ)‖⁻¹ * _ = _
          rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
        rw [e, ← le_div_iff₀' (by positivity), inv_mul_le_iff₀ ha] at h2
        exact h2)
      (fun ν => hdiv (hQ.A_sup ν x₀ (hg.base ν))) (hsmall.trans (by norm_num)) (hsmall.trans (by norm_num)) hx.2
  -- the difference of the covariant differences
  have c2 : ‖D0 (aC S) (Q.base (aC S)) Q.ψ μ x - D0 (aC S) (expMul (aC S) (Q.hatB x₀) 1) Q.ψ μ x‖ ≤
      8 * (s₁ / sp S.L S.k j) * (s₂ / sp S.L S.k j ^ 2) := by
    have e1 : Q.base (aC S) μ x = expU (Complex.I • (aC S • Q.B μ x)) := expMul_one_apply _ _ _
    have e2 : expMul (aC S) (Q.hatB x₀) 1 μ x = expU (Complex.I • (aC S • Q.hatB x₀ μ x)) := expMul_one_apply _ _ _
    have n1 : ‖aC S • Q.B μ x‖ ≤ 1 / 32 := by
      rw [norm_aC_smul]; exact (hnear.smallB μ x hx.1).trans (by norm_num)
    have n2 : ‖aC S • Q.hatB x₀ μ x‖ ≤ 1 / 32 := by
      rw [norm_aC_smul]
      have h2 := mul_le_mul_of_nonneg_left (norm_add_le (Q.B μ x) (Q.A μ x₀)) ha.le
      have h3 := hnear.smallB μ x hx.1
      have h4 := hnear.smallA μ x₀ (hg.base μ)
      show a0 S * ‖Q.B μ x + Q.A μ x₀‖ ≤ _
      linarith only [h2, h3, h4]
    have h5 := norm_Ad_exp_sub_Ad_exp_le n2 n1 (Q.ψ (x + unit _ μ))
    have e3 : aC S • Q.B μ x - aC S • Q.hatB x₀ μ x = -(aC S • Q.A μ x₀) := by
      show aC S • Q.B μ x - aC S • (Q.B μ x + Q.A μ x₀) = _
      rw [smul_add]; abel
    rw [e3, norm_neg, norm_aC_smul] at h5
    rw [D0, D0, Dfw, Dfw, ← smul_sub, sub_sub_sub_cancel_right, e1, e2, norm_smul, norm_inv]
    show ‖((a0 S : ℝ) : ℂ)‖⁻¹ * _ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le, inv_mul_le_iff₀ ha]
    refine h5.trans ?_
    have h6 := hdiv (hQ.A_sup μ x₀ (hg.base μ))
    have h7 : ‖Q.ψ (x + unit _ μ)‖ ≤ s₂ / sp S.L S.k j ^ 2 := (le_div_iff₀' (by positivity)).2 (hQ.ψ.sup _ hx.1.2)
    have h8 := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 ha.le) (by norm_num : (0 : ℝ) ≤ 8)) h7
      (norm_nonneg _) (by positivity)
    exact h8.trans_eq (by ring)
  -- the difference of the divergences
  have hG' : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν, ‖Q.fG x₀ crd ν y‖ ≤ 80 * s₁ / sp S.L S.k j := by
    obtain ⟨k1, -⟩ := norm_gaugedForm_le (X := X) (j := j) hg.chart (hQ.cst_le hg) (by linarith only [hs.small])
      (by linarith only [h1]) (b' := fun ν _ => -Q.cst x₀ ν) (s := 2 * s₁) (s' := 0)
      (by linarith only [h1]) (fun ν x _ => by rw [norm_neg]; exact hQ.cst_le hg ν) fun κ ν x _ => by
        simp only [dF, sub_self, smul_zero, norm_zero, mul_zero, le_refl]
    intro ν y hy
    refine hdiv ((k1 ν y hy).trans ?_)
    have h2 := mul_le_mul_of_nonneg_right hs.small h0
    linarith only [h2, h0]
  have c3 : ‖Ds2 (aC S) (expMul (aC S) (Q.fG x₀ crd) 1) (AdF2 (Q.fg x₀ crd) Q.K) μ x -
      Ds2 (aC S) 1 (AdF2 (Q.fg x₀ crd) Q.K) μ x‖ ≤ 24 * (80 * s₁ / sp S.L S.k j) * (2 * (s₂ / sp S.L S.k j ^ 2)) :=
    norm_Ds2_expMul_sub_le ha (by
        have e : a0 S * (80 * s₁ / sp S.L S.k j) = 80 * (a0 S * (s₁ / sp S.L S.k j)) := by ring
        rw [e]; linarith only [hsmall])
      (fun ν hν => by
        obtain ⟨b1, -, b3, -⟩ := (hx.2 ν hν).2
        exact hG' ν _ ⟨b1, b3⟩)
      fun ν hν => by
        obtain ⟨b1, b2, b3, b4⟩ := (hx.2 ν hν).2
        refine (nAd _ b1 _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        exact (le_div_iff₀' (by positivity)).2 (hQ.K.sup ν μ _ hν ⟨b1, b3, b2, by rwa [add_right_comm]⟩)
  -- the sum
  have c0 : ‖Q.p μ x‖ ≤ s₂ / sp S.L S.k j ^ 3 := (le_div_iff₀' (by positivity)).2 (hQ.p μ x hx)
  have e0 : (Q.fin hG X x₀ crd).p μ x = Ad (Q.fg x₀ crd x) (Q.hatp hG x₀ μ x) +
      (Ds2 (aC S) (expMul (aC S) (Q.fG x₀ crd) 1) (AdF2 (Q.fg x₀ crd) Q.K) μ x -
        Ds2 (aC S) 1 (AdF2 (Q.fg x₀ crd) Q.K) μ x) := ite_eq_left hx
  have n0 : ‖Q.hatp hG x₀ μ x‖ ≤ _ := norm_add₃_le.trans (add_le_add (add_le_add c0 c1) c2)
  have n1 := (nAd x hx.1.1 (Q.hatp hG x₀ μ x)).trans (mul_le_mul_of_nonneg_left n0 (by norm_num))
  rw [e0]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add n1 c3)) (by positivity)).trans ?_
  have e1 : sp S.L S.k j ^ 3 * (2 * (s₂ / sp S.L S.k j ^ 3 + 2 ^ 26 * Real.sqrt N * (s₁ / sp S.L S.k j) *
      (s₂ / sp S.L S.k j ^ 2 + (s₁ / sp S.L S.k j + s₁ / sp S.L S.k j) ^ 2) +
        8 * (s₁ / sp S.L S.k j) * (s₂ / sp S.L S.k j ^ 2)) +
          24 * (80 * s₁ / sp S.L S.k j) * (2 * (s₂ / sp S.L S.k j ^ 2))) =
      2 * s₂ + 2 ^ 27 * (Real.sqrt N * (s₁ * s₂)) + 2 ^ 29 * (Real.sqrt N * (s₁ * s₁ ^ 2)) + 3856 * (s₁ * s₂) := by
    field_simp
    ring
  rw [e1]
  have m1 : s₁ * s₂ ≤ s₁ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hs.le h0
  have m2 : s₁ * s₁ ^ 2 ≤ s₁ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (h1.trans (by norm_num))
  have hN0 := Real.sqrt_nonneg (N : ℝ)
  have m3 := mul_le_mul_of_nonneg_left m1 hN0
  have m4 := mul_le_mul_of_nonneg_left m2 hN0
  have hsq := sq_nonneg s₁
  have m5 : s₂ + s₁ ^ 2 ≤ δ * (s₂ + s₁ ^ 2) := le_mul_of_one_le_left (add_nonneg hs2 hsq) hδ
  have m6 := mul_le_mul_of_nonneg_left m5 (show 0 ≤ 2 ^ 30 * Real.sqrt N by positivity)
  have m7 := mul_le_mul_of_nonneg_right hN1 hs2
  have m8 := mul_le_mul_of_nonneg_right hN1 hsq
  refine le_trans ?_ m6
  rw [mul_add, mul_assoc, mul_assoc]
  linarith only [m1, m3, m4, m7, m8, hs2, hsq]

end Numbers

end CoreLean.WilsonLoop

end
