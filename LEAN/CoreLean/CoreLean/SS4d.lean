module

public import CoreLean.SS4c
public import CoreLean.SA2e

@[expose] public section

/-! # `prop:space-stability`, SS4d: the Hölder number of `K'`

Proof of `prop:space-stability`(i), "The second entry": with the covariant differences along `γ`
(`path_difference_le`) and the ladder for `W_{μν}` (`ladder_W_le`), "these two bounds and the bounds of `𝖾` give
[...] `a²‖E‖^{(j)}_{β,X} ≤ 48α₁ρ`, where we used `2√Nα₀ ≤ 1`, while [...] `a²‖D_U𝐀‖^{(j)}_{β,X}` [is] at most `2ρ` by
`eq:shift-domain`. Hence [...] `a²‖K'‖^{(j)}_{β,X}` [is] at most `3ρ`." Here `|x − x'|₁ ≤ a(|x − x'|₁/a)^β`
(`holder_factor_len`).
* `Eform`, `E_term_le`: `‖Ad_{U(γ)}E_{μν}(x') − E_{μν}(x)‖ ≤ 16‖𝔷‖(a₀d‖∇𝐀‖ + 2dβ‖𝐀‖) + 16a₀d‖∇𝔷‖‖𝐀‖`;
* `squareOffsets_comm`, `Kprime_holder`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable (S : SeqDom)

/-- The `2`-form `E` of the proof: `E_{μν}(x) = 𝖾(𝔷_μ(x), W_{μν}(x)) − 𝖾(𝔷_ν(x), W_{νμ}(x))`. -/
def Eform (Uc : Config N (SequenceAverages.N0 S)) (z A : Form1 N (SequenceAverages.N0 S)) :
    Form2 N (SequenceAverages.N0 S) :=
  fun μ ν x => efun (a0 S) (z μ x) (Ad (Uc μ x) (A ν (x + unit _ μ))) -
    efun (a0 S) (z ν x) (Ad (Uc ν x) (A μ (x + unit _ ν)))

/-- **The differences of `E` along a path** (see the module documentation). -/
theorem E_term_le {X : Set (Tor (ellT S.L S.mT))} (Uc : Config N (SequenceAverages.N0 S))
    (hU : LatticeKappa.IsGField G Uc) (z A : Form1 N (SequenceAverages.N0 S)) {μ ν : Fin 4}
    {x : Site (SequenceAverages.N0 S)} {γ : List (Bond (SequenceAverages.N0 S))} (hγ : Transports.IsPath x γ)
    (hLμ : LadderIn (fineSet S X) (unit _ μ) γ) (hLν : LadderIn (fineSet S X) (unit _ ν) γ)
    (hLμν : LadderIn (fineSet S X) (unit _ ν) (γ.map (Bond.shift · (unit _ μ))))
    (hLνμ : LadderIn (fineSet S X) (unit _ μ) (γ.map (Bond.shift · (unit _ ν))))
    (hb1 : Transports.pend x γ + unit _ μ ∈ bondsOf (fineSet S X) ν)
    (hb2 : Transports.pend x γ + unit _ ν ∈ bondsOf (fineSet S X) μ)
    (hb3 : x + unit _ μ ∈ bondsOf (fineSet S X) ν) (hb4 : x + unit _ ν ∈ bondsOf (fineSet S X) μ)
    (hz : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → a0 S * ‖z κ y‖ ≤ 1 / 32)
    (hxμ : x ∈ bondsOf (fineSet S X) μ) (hxν : x ∈ bondsOf (fineSet S X) ν)
    (hx'μ : Transports.pend x γ ∈ bondsOf (fineSet S X) μ) (hx'ν : Transports.pend x γ ∈ bondsOf (fineSet S X) ν)
    {β : ℝ} (hβ : 0 ≤ β) (hP : PlaqBound Uc (fineSet S X) β) :
    ‖Ad (Uc.hol γ) (Eform S Uc z A μ ν (Transports.pend x γ)) - Eform S Uc z A μ ν x‖ ≤
      16 * sup1On S X z * (a0 S * γ.length * supGradOn S X Uc A + 2 * (γ.length * β) * sup1On S X A) +
        16 * (a0 S * γ.length * supGradOn S X Uc z) * sup1On S X A := by
  have ha := a0_pos S
  set x' := Transports.pend x γ with hx'
  set g := Uc.hol γ with hg
  have hgG : g ∈ G.carrier := hU.hol_mem γ
  have pz : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → ‖z κ y‖ ≤ sup1On S X z := fun κ y hy =>
    le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
      (f := fun q => ‖z q.1 q.2‖) (a := (κ, y)) hy
  have pA : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → ‖A κ y‖ ≤ sup1On S X A := fun κ y hy =>
    le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
      (f := fun q => ‖A q.1 q.2‖) (a := (κ, y)) hy
  have hz0 : 0 ≤ sup1On S X z := supOn_nonneg fun _ => norm_nonneg _
  have hA0 : 0 ≤ sup1On S X A := supOn_nonneg fun _ => norm_nonneg _
  -- one of the two terms of `E`
  have one : ∀ (κ la : Fin 4), x' ∈ bondsOf (fineSet S X) κ → x ∈ bondsOf (fineSet S X) κ →
      x + unit _ κ ∈ bondsOf (fineSet S X) la →
      ‖Ad g (Ad (Uc κ x') (A la (x' + unit _ κ))) - Ad (Uc κ x) (A la (x + unit _ κ))‖ ≤
        a0 S * γ.length * supGradOn S X Uc A + 2 * (γ.length * β) * sup1On S X A →
      ‖Ad g (z κ x') - z κ x‖ ≤ a0 S * γ.length * supGradOn S X Uc z →
      ‖efun (a0 S) (Ad g (z κ x')) (Ad g (Ad (Uc κ x') (A la (x' + unit _ κ)))) -
          efun (a0 S) (z κ x) (Ad (Uc κ x) (A la (x + unit _ κ)))‖ ≤
        8 * sup1On S X z * (a0 S * γ.length * supGradOn S X Uc A + 2 * (γ.length * β) * sup1On S X A) +
          8 * (a0 S * γ.length * supGradOn S X Uc z) * sup1On S X A := by
    intro κ la h1 h2 h3 hW hZ
    have hZ' : a0 S * ‖Ad g (z κ x')‖ ≤ 1 / 32 := by rw [GaugeGroup.opNorm_Ad hgG]; exact hz κ x' h1
    have hl := efun_lipschitz ha (hz κ x h2) hZ' (Ad (Uc κ x) (A la (x + unit _ κ)))
      (Ad g (Ad (Uc κ x') (A la (x' + unit _ κ))))
    rw [GaugeGroup.opNorm_Ad hgG] at hl
    have hn : ‖Ad (Uc κ x) (A la (x + unit _ κ))‖ ≤ sup1On S X A := by
      rw [GaugeGroup.opNorm_Ad (hU κ x)]; exact pA la _ h3
    have k1 := mul_le_mul (pz κ x' h1) hW (norm_nonneg _) hz0
    have k2 := mul_le_mul hZ hn (norm_nonneg _)
      (mul_nonneg (mul_nonneg ha.le (Nat.cast_nonneg _)) (supOn_nonneg fun _ => norm_nonneg _))
    have e1 : 8 * ‖z κ x'‖ * ‖Ad g (Ad (Uc κ x') (A la (x' + unit _ κ))) - Ad (Uc κ x) (A la (x + unit _ κ))‖ =
        8 * (‖z κ x'‖ * ‖Ad g (Ad (Uc κ x') (A la (x' + unit _ κ))) - Ad (Uc κ x) (A la (x + unit _ κ))‖) := by
      ring
    have e2 : 8 * ‖Ad g (z κ x') - z κ x‖ * ‖Ad (Uc κ x) (A la (x + unit _ κ))‖ =
        8 * (‖Ad g (z κ x') - z κ x‖ * ‖Ad (Uc κ x) (A la (x + unit _ κ))‖) := by ring
    have e3 : 8 * sup1On S X z * (a0 S * γ.length * supGradOn S X Uc A + 2 * (γ.length * β) * sup1On S X A) =
        8 * (sup1On S X z * (a0 S * γ.length * supGradOn S X Uc A + 2 * (γ.length * β) * sup1On S X A)) := by ring
    have e4 : 8 * (a0 S * γ.length * supGradOn S X Uc z) * sup1On S X A =
        8 * (a0 S * γ.length * supGradOn S X Uc z * sup1On S X A) := by ring
    linarith only [hl, k1, k2, e1, e2, e3, e4]
  have Wμ := ladder_W_le S Uc hU A (μ := μ) (ν := ν) hγ hLμ hLμν hb1 hβ hP
  have Wν := ladder_W_le S Uc hU A (μ := ν) (ν := μ) hγ hLν hLνμ hb2 hβ hP
  have Zμ := path_difference_le S Uc hU z (μ := μ) hγ hLμ
  have Zν := path_difference_le S Uc hU z (μ := ν) hγ hLν
  have o1 := one μ ν hx'μ hxμ hb3 Wμ Zμ
  have o2 := one ν μ hx'ν hxν hb4 Wν Zν
  have e : Ad g (Eform S Uc z A μ ν x') - Eform S Uc z A μ ν x =
      (efun (a0 S) (Ad g (z μ x')) (Ad g (Ad (Uc μ x') (A ν (x' + unit _ μ)))) -
        efun (a0 S) (z μ x) (Ad (Uc μ x) (A ν (x + unit _ μ)))) -
      (efun (a0 S) (Ad g (z ν x')) (Ad g (Ad (Uc ν x') (A μ (x' + unit _ ν)))) -
        efun (a0 S) (z ν x) (Ad (Uc ν x) (A μ (x + unit _ ν)))) := by
    simp only [Eform, Ad_sub, efun_Ad]
    abel
  rw [e]
  have t := norm_sub_le
    (efun (a0 S) (Ad g (z μ x')) (Ad g (Ad (Uc μ x') (A ν (x' + unit _ μ)))) -
      efun (a0 S) (z μ x) (Ad (Uc μ x) (A ν (x + unit _ μ))))
    (efun (a0 S) (Ad g (z ν x')) (Ad g (Ad (Uc ν x') (A μ (x' + unit _ ν)))) -
      efun (a0 S) (z ν x) (Ad (Uc ν x) (A μ (x + unit _ ν))))
  linarith only [t, o1, o2]

theorem squareOffsets_comm (μ ν : Fin 4) : squareOffsets μ ν = squareOffsets ν μ := by
  ext o
  simp only [squareOffsets, Finset.mem_insert, Finset.mem_singleton]
  rw [add_comm (Pi.single μ 1)]
  tauto

theorem pairBox_congr {O O' : Finset (Fin 4 → ℤ)} (h : O = O') (hO : O.Nonempty) (hO' : O'.Nonempty)
    (x x' : Site (SequenceAverages.N0 S)) : pairBox S O hO x x' = pairBox S O' hO' x x' := by
  subst h; rfl

/-- **`a²‖K'‖^{(j)}_{β,X} ≤ 3ρ`.** -/
theorem Kprime_holder (hG : G.LieInput) {Q : PairSetting hG S} {j : ℕ} (hjk : j ≤ S.k)
    {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ : ℝ} {q : PairOn (N := N) S X}
    {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}
    (hq : PairConditions Q j X α₀ α₁ γ₀ q U A') (A : Form1 N (SequenceAverages.N0 S)) {ρ : ℝ}
    (hA1 : sp S.L S.k j * sup1On S X A ≤ ρ)
    (hA2 : sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) A ≤ ρ)
    (hA3 : sp S.L S.k j ^ 2 * holderGradOn S X j (supportedConfigValue S (fineSet S X) U) Q.βd A ≤ ρ)
    (hα₀ : 0 ≤ α₀) (hsm : Real.sqrt N * α₀ ≤ 1 / 512) (hα₁ : 512 * α₁ ≤ 1) :
    sp S.L S.k j ^ 2 * holder2On S X j (supportedConfigValue S (fineSet S X) U) Q.βd
      (D1 (aC S) (pairConfig S q) A) ≤ 3 * ρ := by
  set Uc := supportedConfigValue S (fineSet S X) U with hUc
  set z := formValue S X A' with hz
  have ha := a0_pos S
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hLpos : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hLj0 : (0 : ℝ) < (S.L : ℝ) ^ j := by positivity
  have haLj : a0 S * (S.L : ℝ) ^ j = sp S.L S.k j := by simp only [sp, a0]; ring
  have haj : a0 S ≤ sp S.L S.k j := by
    rw [← haLj]; exact le_mul_of_one_le_right ha.le (one_le_pow₀ (by exact_mod_cast S.Lpos))
  have hβ0 := Q.βd_pos.le
  have hβ1 := Q.βd_lt_one.le
  have hnz0 : 0 ≤ sup1On S X z := supOn_nonneg fun _ => norm_nonneg _
  have hnA0 : 0 ≤ sup1On S X A := supOn_nonneg fun _ => norm_nonneg _
  have hgz0 : 0 ≤ supGradOn S X Uc z := supOn_nonneg fun _ => norm_nonneg _
  have hgA0 : 0 ≤ supGradOn S X Uc A := supOn_nonneg fun _ => norm_nonneg _
  have hα₁0 : 0 ≤ α₁ := le_trans (mul_nonneg hsj.le hnz0) hq.form_sup
  have hρ0 : 0 ≤ ρ := le_trans (mul_nonneg hsj.le hnA0) hA1
  have hUG : LatticeKappa.IsGField G Uc := fun κ y => by
    rw [hUc]; unfold supportedConfigValue
    split_ifs
    · exact hq.real_mem _
    · exact G.carrier.one_mem
  have hrep : ∀ κ y, y ∈ bondsOf (fineSet S X) κ →
      pairConfig S q κ y = expU ((Complex.I * aC S) • z κ y) * Uc κ y := fun κ y hy => by
    show supportedConfigValue S (fineSet S X) q.1 κ y = _
    rw [configValue_on S q.1 hy, hUc, configValue_on S U hy, hz, formValue_on S A' hy]
    exact hq.rep _
  have sz : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → a0 S * ‖z κ y‖ ≤ 1 / 32 := fun κ y hy => by
    have h0 : ‖z κ y‖ ≤ sup1On S X z :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
        (f := fun q => ‖z q.1 q.2‖) (a := (κ, y)) hy
    have h1 := mul_le_mul haj h0 (norm_nonneg _) hsj.le
    linarith only [h1, hq.form_sup, hα₁]
  -- the plaquettes of `U` in the operator norm: `β' = √Nα₀(a₀/a)²`
  set β' := Real.sqrt N * α₀ * (a0 S / sp S.L S.k j) ^ 2 with hβ'
  have hβ'0 : 0 ≤ β' := by positivity
  have hPB : PlaqBound Uc (fineSet S X) β' := fun μ ν x hne hP => by
    have h1 := opNorm_le_sqrt_mul_hs (((plaq Uc μ ν x : GLN) : Mat) - 1)
    have h2 := mul_le_mul_of_nonneg_left (hq.real_plaq μ ν x hne hP) (Real.sqrt_nonneg (N : ℝ))
    rw [hβ']; linarith only [h1, h2]
  -- `sp² L^j C₁ ≤ ρ`, `C₁ = 16‖𝔷‖(a₀‖∇𝐀‖ + 2β'‖𝐀‖) + 16a₀‖∇𝔷‖‖𝐀‖`
  set C₁ := 16 * sup1On S X z * (a0 S * supGradOn S X Uc A + 2 * β' * sup1On S X A) +
    16 * (a0 S * supGradOn S X Uc z) * sup1On S X A with hC₁
  have hC₁0 : 0 ≤ C₁ :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hnz0) (add_nonneg (mul_nonneg ha.le hgA0)
      (mul_nonneg (mul_nonneg (by norm_num) hβ'0) hnA0))) (mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg ha.le hgz0)) hnA0)
  have hC₁ρ : sp S.L S.k j ^ 2 * ((S.L : ℝ) ^ j * C₁) ≤ ρ := by
    have k1 := mul_le_mul hq.form_sup hA2 (by positivity) hα₁0
    have k2 := mul_le_mul hq.form_grad hA1 (by positivity) hα₁0
    have k3 := mul_le_mul hq.form_sup hA1 (by positivity) hα₁0
    have hq1 : a0 S / sp S.L S.k j ≤ 1 := (div_le_one hsj).2 haj
    have hq0 : 0 ≤ a0 S / sp S.L S.k j := (div_pos ha hsj).le
    have k4 : Real.sqrt N * α₀ * (a0 S / sp S.L S.k j) ≤ 1 / 512 :=
      (mul_le_of_le_one_right (by positivity) hq1).trans hsm
    have k5 := mul_le_mul k4 k3 (by positivity) (by norm_num)
    have e : sp S.L S.k j ^ 2 * ((S.L : ℝ) ^ j * C₁) =
        16 * ((sp S.L S.k j * sup1On S X z) * (sp S.L S.k j ^ 2 * supGradOn S X Uc A)) +
        32 * ((Real.sqrt N * α₀ * (a0 S / sp S.L S.k j)) *
          ((sp S.L S.k j * sup1On S X z) * (sp S.L S.k j * sup1On S X A))) +
        16 * ((sp S.L S.k j ^ 2 * supGradOn S X Uc z) * (sp S.L S.k j * sup1On S X A)) := by
      rw [hC₁, hβ', ← haLj]; field_simp; ring
    rw [e]
    have k6 := mul_le_mul_of_nonneg_right hα₁ hρ0
    linarith only [k1, k2, k5, k6, hρ0]
  -- the Hölder number
  have hH : holder2On S X j Uc Q.βd (D1 (aC S) (pairConfig S q) A) ≤
      2 * holderGradOn S X j Uc Q.βd A + (S.L : ℝ) ^ j * C₁ := by
    refine (holderNormOn_le_iff (add_nonneg (mul_nonneg (by norm_num) holderNormOn_nonneg)
      (mul_nonneg hLj0.le hC₁0))).2 fun i x x' γ hP hne hd hγ => ?_
    obtain ⟨μ, ν⟩ := i
    obtain ⟨hμν, hbox⟩ := hP
    have hn := fourD1_lt S hjk hd
    have hO := squareOffsets_nonempty μ ν
    have h0 : (0 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
    have hoμ : (Pi.single μ 1 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
    have hoν : (Pi.single ν 1 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
    have hoμν : (Pi.single μ 1 + Pi.single ν 1 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
    have uμν : (fun κ => ((((Pi.single μ 1 + Pi.single ν 1 : Fin 4 → ℤ)) κ : ℤ) : ZMod (SequenceAverages.N0 S))) =
        unit _ μ + unit _ ν := by
      rw [← unit_eq_single, ← unit_eq_single]; funext κ; simp
    have uνμ : unit (SequenceAverages.N0 S) μ + unit _ ν = unit _ ν + unit _ μ := add_comm _ _
    have Lμ := ladderIn_of_pairBox S hO h0 hoμ hγ hn hbox
    have Lν := ladderIn_of_pairBox S hO h0 hoν hγ hn hbox
    have Lμν := ladderIn_of_pairBox S hO h0 hoμν hγ hn hbox
    rw [unit_eq_single] at Lμ Lν
    rw [uμν] at Lμν
    have shiftL : ∀ (κ la : Fin 4), LadderIn (fineSet S X) (unit _ κ) γ →
        LadderIn (fineSet S X) (unit _ κ + unit _ la) γ →
        LadderIn (fineSet S X) (unit _ la) (γ.map (Bond.shift · (unit _ κ))) := fun κ la h1 h2 t ht => by
      obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
      obtain ⟨-, -, a1, a2⟩ := h1 t0 ht0
      obtain ⟨-, -, a3, a4⟩ := h2 t0 ht0
      refine ⟨a1, ?_, ?_, ?_⟩
      · rw [Bond.shift_plus]; exact a2
      · show t0.site + unit _ κ + unit _ la ∈ _; rw [add_assoc]; exact a3
      · rw [Bond.shift_plus, add_assoc]; exact a4
    have Lμν' := shiftL μ ν Lμ Lμν
    have Lνμ' := shiftL ν μ Lν (by rw [← uνμ]; exact Lμν)
    -- the sites `x`, `x'` and their translates
    have hpx : Blocks.d1 x x + Blocks.d1 x x' = Blocks.d1 x x' := by rw [Transports.d1_self, zero_add]
    have hpx' : Blocks.d1 x x' + Blocks.d1 x' x' = Blocks.d1 x x' := by rw [Transports.d1_self, add_zero]
    have off : ∀ p, Blocks.d1 x p + Blocks.d1 p x' = Blocks.d1 x x' →
        p ∈ fineSet S X ∧ p + unit _ μ ∈ fineSet S X ∧ p + unit _ ν ∈ fineSet S X ∧
          p + unit _ μ + unit _ ν ∈ fineSet S X := fun p hp => by
      have a0' := pairBox_offset S hO h0 hp hn
      have a1 := pairBox_offset S hO hoμ hp hn
      have a2 := pairBox_offset S hO hoν hp hn
      have a3 := pairBox_offset S hO hoμν hp hn
      rw [unit_eq_single] at a1 a2
      rw [uμν, ← add_assoc] at a3
      have e0 : (p + fun κ => (((0 : Fin 4 → ℤ) κ : ℤ) : ZMod (SequenceAverages.N0 S))) = p := by
        funext κ; simp
      rw [e0] at a0'
      exact ⟨hbox a0', hbox a1, hbox a2, hbox a3⟩
    obtain ⟨x0, x1, x2, x3⟩ := off x hpx
    obtain ⟨y0, y1, y2, y3⟩ := off x' hpx'
    have x3' : x + unit _ ν + unit _ μ ∈ fineSet S X := by rwa [add_right_comm]
    have y3' : x' + unit _ ν + unit _ μ ∈ fineSet S X := by rwa [add_right_comm]
    have hend : Transports.pend x γ = x' := hγ.2.1
    have hEt := E_term_le S Uc hUG z A hγ.1 Lμ Lν Lμν' Lνμ' (by rw [hend]; exact ⟨y1, y3⟩)
      (by rw [hend]; exact ⟨y2, y3'⟩) ⟨x1, x3⟩ ⟨x2, x3'⟩ sz ⟨x0, x1⟩ ⟨x0, x2⟩ (by rw [hend]; exact ⟨y0, y1⟩)
      (by rw [hend]; exact ⟨y0, y2⟩) hβ'0 hPB
    rw [hend, hγ.2.2] at hEt
    -- the decomposition `K' = D_U𝐀 + E` at `x` and `x'`
    have dx := Kprime_decomp S (pairConfig S q) Uc z A (hrep μ x ⟨x0, x1⟩) (hrep ν x ⟨x0, x2⟩)
    have dx' := Kprime_decomp S (pairConfig S q) Uc z A (hrep μ x' ⟨y0, y1⟩) (hrep ν x' ⟨y0, y2⟩)
    have hsplit : Ad (Uc.hol γ) (D1 (aC S) (pairConfig S q) A μ ν x') - D1 (aC S) (pairConfig S q) A μ ν x =
        (Ad (Uc.hol γ) (Transports.gradU (aC S) Uc A (μ, ν) x') - Transports.gradU (aC S) Uc A (μ, ν) x) -
        (Ad (Uc.hol γ) (Transports.gradU (aC S) Uc A (ν, μ) x') - Transports.gradU (aC S) Uc A (ν, μ) x) +
        (Ad (Uc.hol γ) (Eform S Uc z A μ ν x') - Eform S Uc z A μ ν x) := by
      show Ad (Uc.hol γ) (D1 (aC S) (pairConfig S q) A μ ν x') - D1 (aC S) (pairConfig S q) A μ ν x = _
      rw [dx, dx']
      simp only [D1, Eform, Transports.gradU, Ad_sub, Ad_add]
      abel
    -- the two Hölder terms of `∇_U𝐀`
    have hfin := Transports.holderTerms_finite.subset (holderTermsOn_subset S.L j Uc Q.βd
      (Transports.gradU (aC S) Uc A)
      (fun q x x' => pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X))
    have T1 : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-Q.βd) *
        ‖Ad (Uc.hol γ) (Transports.gradU (aC S) Uc A (μ, ν) x') - Transports.gradU (aC S) Uc A (μ, ν) x‖ ≤
        holderGradOn S X j Uc Q.βd A :=
      le_csSup hfin.bddAbove ⟨(μ, ν), x, x', γ, hbox, hne, hd, hγ, rfl⟩
    have hbox' : pairBox S (squareOffsets ν μ) (squareOffsets_nonempty ν μ) x x' ⊆ X := by
      rw [pairBox_congr S (squareOffsets_comm ν μ) _ hO]; exact hbox
    have T2 : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-Q.βd) *
        ‖Ad (Uc.hol γ) (Transports.gradU (aC S) Uc A (ν, μ) x') - Transports.gradU (aC S) Uc A (ν, μ) x‖ ≤
        holderGradOn S X j Uc Q.βd A :=
      le_csSup hfin.bddAbove ⟨(ν, μ), x, x', γ, hbox', hne, hd, hγ, rfl⟩
    -- the term of `E`: `(d/L^j)^{-β}d ≤ L^j`
    have hF0 : 0 ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-Q.βd) := Real.rpow_nonneg (by positivity) _
    have T3 : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-Q.βd) *
        ‖Ad (Uc.hol γ) (Eform S Uc z A μ ν x') - Eform S Uc z A μ ν x‖ ≤ (S.L : ℝ) ^ j * C₁ := by
      have eB : 16 * sup1On S X z * (a0 S * (Blocks.d1 x x' : ℝ) * supGradOn S X Uc A +
          2 * ((Blocks.d1 x x' : ℝ) * β') * sup1On S X A) +
          16 * (a0 S * (Blocks.d1 x x' : ℝ) * supGradOn S X Uc z) * sup1On S X A = (Blocks.d1 x x' : ℝ) * C₁ := by
        rw [hC₁]; ring
      rw [eB] at hEt
      by_cases hd0 : (Blocks.d1 x x' : ℝ) = 0
      · rw [hd0, zero_div, Real.zero_rpow (by linarith [Q.βd_pos] : -Q.βd ≠ 0), zero_mul]
        positivity
      · have hdpos : (0 : ℝ) < Blocks.d1 x x' := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hd0)
        have hdL : (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ j := by exact_mod_cast hd
        have hfl := WalkFamilies.holder_factor_len hdpos hdL hβ0 hβ1
        have k1 := mul_le_mul_of_nonneg_left hEt hF0
        have k2 := mul_le_mul_of_nonneg_right hfl hC₁0
        have e3 : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-Q.βd) * ((Blocks.d1 x x' : ℝ) * C₁) =
            ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-Q.βd) * (Blocks.d1 x x' : ℝ) * C₁ := by ring
        linarith only [k1, k2, e3]
    rw [hsplit]
    generalize ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-Q.βd) = F at hF0 T1 T2 T3 ⊢
    generalize Ad (Uc.hol γ) (Transports.gradU (aC S) Uc A (μ, ν) x') - Transports.gradU (aC S) Uc A (μ, ν) x =
      a1 at T1 ⊢
    generalize Ad (Uc.hol γ) (Transports.gradU (aC S) Uc A (ν, μ) x') - Transports.gradU (aC S) Uc A (ν, μ) x =
      a2 at T2 ⊢
    generalize Ad (Uc.hol γ) (Eform S Uc z A μ ν x') - Eform S Uc z A μ ν x = a3 at T3 ⊢
    have m1 := mul_le_mul_of_nonneg_left (norm_add_le (a1 - a2) a3) hF0
    have m2 := mul_le_mul_of_nonneg_left (norm_sub_le a1 a2) hF0
    rw [mul_add] at m1 m2
    show F * ‖a1 - a2 + a3‖ ≤ 2 * holderGradOn S X j Uc Q.βd A + (S.L : ℝ) ^ j * C₁
    linarith only [m1, m2, T1, T2, T3]
  have m := mul_le_mul_of_nonneg_left hH (sq_nonneg (sp S.L S.k j))
  have e : sp S.L S.k j ^ 2 * (2 * holderGradOn S X j Uc Q.βd A + (S.L : ℝ) ^ j * C₁) =
      2 * (sp S.L S.k j ^ 2 * holderGradOn S X j Uc Q.βd A) + sp S.L S.k j ^ 2 * ((S.L : ℝ) ^ j * C₁) := by ring
  linarith only [m, e, hA3, hC₁ρ]

end RetainedSmallField
end CoreLean

end
