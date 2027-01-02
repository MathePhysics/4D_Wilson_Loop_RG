module

public import CoreLean.MovedPlaquette
public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.CurrentRemainderOn
public import CoreLean.WilsonLoop.Core.ExplicitExcess
public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.StepWordExpansion
public import CoreLean.WilsonLoop.Lattice.GFieldLie

/-!
# Cutting off the comparison at the real centre

Core `eq:current-expansion`, `cor:moved-plaquette` and `prop:membership-chain`.
Only the transition requires a logarithm. The continuation uses the
centre itself wherever the cut-off is one.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {S : Scales}
  {U V : Config N S.size} {H : Form1 N S.size} {χ : Site S.size → ℝ}
  {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {X : Finset (Site S.size)} {h : ℕ} {a E t : ℝ} {μ ν : Fin 4} {x : Site S.size}

private def centreDiff (S : Scales) (χ : Site S.size → ℝ) (p : Fin 4) (y : Site S.size) : ℝ :=
  (S.spacing 0)⁻¹ * (χ (y + unit _ p) - χ y)

/-- **A cut-off function near one site**, in the unit `a` with the constant `κ`: its values are in `[0, 1]`, and its first and second difference quotients which start within the distance one of `x` are at most `κ / a` and `κ / a²`. A function adapted to the layers of a sequence of domains has this in the unit of every layer. -/
structure IsCutoffAt (S : Scales) (a κ : ℝ) (χ : Site S.size → ℝ) (x : Site S.size) : Prop where
  /-- The values lie in the unit interval. -/
  mem_Icc : ∀ y, χ y ∈ Set.Icc (0 : ℝ) 1
  /-- The first difference quotients near the site. -/
  diff_le : ∀ y, dinf y x ≤ 1 → ∀ p, a * |(S.spacing 0)⁻¹ * (χ (y + unit _ p) - χ y)| ≤ κ
  /-- The second difference quotients near the site. -/
  second_diff_le : ∀ y, dinf y x ≤ 1 → ∀ ν p, a ^ 2 * |(S.spacing 0)⁻¹ * ((S.spacing 0)⁻¹ * (χ (y + unit _ ν + unit _ p) - χ (y + unit _ ν)) - (S.spacing 0)⁻¹ * (χ (y + unit _ p) - χ y))| ≤ κ

theorem IsCutoffAt.nonneg {κ : ℝ} (hχ : IsCutoffAt S a κ χ x) (ha : 0 ≤ a) : 0 ≤ κ :=
  (mul_nonneg ha (abs_nonneg _)).trans (hχ.diff_le x (by rw [dinf_self]; exact zero_le_one) 0)

/-- A cut-off function in the unit `a_h` is one near every site, in every smaller unit. -/
theorem IsUnitCutoff.isCutoffAt (hχ : IsUnitCutoff S h 2 χ) (ha : 0 ≤ a) (hah : a ≤ S.spacing h) (x : Site S.size) : IsCutoffAt S a 2 χ x where
  mem_Icc := hχ.mem_Icc
  diff_le y _ p := hχ.mul_abs_inv_mul_sub_le hah y p
  second_diff_le y _ ν p := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hah 2) (abs_nonneg _)).trans ?_
    have h₀ : 0 < S.spacing 0 := S.spacing_pos 0
    rw [← mul_sub, ← mul_assoc, ← sq, abs_mul, abs_pow, abs_inv, abs_of_pos h₀,
      ← mul_assoc, ← mul_pow, S.spacing_eq_pow_mul h, mul_assoc, mul_inv_cancel₀ h₀.ne', mul_one]
    exact hχ.second_diff_le y ν p

private theorem centreBackward {κ : ℝ} (hU : IsGField G U) (hχ : IsCutoffAt S a κ χ x)
    (ha : 0 < a)
    (hx : unitNorm U H a x ≤ E) (hy : unitNorm U H a (x - unit _ ν) ≤ E) (p q : Fin 4) :
    a ^ 3 * ‖Dbw (S.spacing 0 : ℂ) U ν
      (gradU (S.spacing 0 : ℂ) U (scaleForm (fun y ↦ (χ y : ℂ)) H) (p,q)) x -
      (χ x : ℂ) • Dbw (S.spacing 0 : ℂ) U ν (gradU (S.spacing 0 : ℂ) U H (p,q)) x‖ ≤
      5 * (κ * E) := by
  have hκ : 0 ≤ κ := hχ.nonneg ha.le
  have hxx : dinf x x ≤ 1 := by rw [dinf_self]; exact zero_le_one
  have hyx : dinf (x - unit _ ν) x ≤ 1 := by rw [dinf_comm]; exact dinf_self_sub_unit x ν
  let y := x - unit _ ν
  let V := U.val ⟨x, ν, false⟩
  let F := gradU (S.spacing 0 : ℂ) U H (p,q)
  let d := centreDiff S χ
  let B := Dbw (S.spacing 0 : ℂ) U ν (H q) x
  have hv : V ∈ G.carrier := G.carrier.inv_mem (hU ν y)
  have he : y + unit _ ν = x := sub_add_cancel _ _
  have eqn : Dbw (S.spacing 0 : ℂ) U ν
        (gradU (S.spacing 0 : ℂ) U (scaleForm (fun z ↦ (χ z : ℂ)) H) (p,q)) x -
        (χ x : ℂ) • Dbw (S.spacing 0 : ℂ) U ν F x =
      (d p y : ℂ) • Ad V (F y) - (d ν y : ℂ) • Ad V (F y) -
      (d p x : ℂ) • F x + (d p y : ℂ) • B -
      (centreDiff S (d p) ν y : ℂ) • H q x := by
    simp only [B, Dbw, gradU_scaleForm, Ad_add, Ad_smul, F, V, d, centreDiff,
      show x - unit _ ν = y from rfl, he, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_sub]
    module
  have hd (i z) (hz : dinf z x ≤ 1) : a * ‖(d i z : ℂ)‖ ≤ κ := by
    rw [Complex.norm_real]
    exact hχ.diff_le z hz i
  have hd₂ : a ^ 2 * ‖(centreDiff S (d p) ν y : ℂ)‖ ≤ κ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hχ.second_diff_le y hyx ν p
  have prod (i z) (hz : dinf z x ≤ 1) {M : Matrix (Fin N) (Fin N) ℂ} (hm : a ^ 2 * ‖M‖ ≤ E) :
      a ^ 3 * ‖(d i z : ℂ) • M‖ ≤ κ * E := by
    rw [norm_smul, show a ^ 3 = a * a ^ 2 by ring, mul_mul_mul_comm]
    exact mul_le_mul (hd i z hz) hm (by positivity) hκ
  have hf : a ^ 2 * ‖Ad V (F y)‖ ≤ E := by
    rw [G.opNorm_Ad hv]
    exact (sq_mul_norm_gradU_le_unitNorm ha.le (p,q)).trans hy
  have hb : a ^ 2 * ‖B‖ ≤ E := by
    rw [show B = -Ad V (Dfw (S.spacing 0 : ℂ) U ν (H q) y) from
      Dbw_eq_neg_Ad_Dfw _ U ν (H q) x, norm_neg, G.opNorm_Ad hv]
    exact (sq_mul_norm_gradU_le_unitNorm ha.le (ν,q)).trans hy
  have last : a ^ 3 * ‖(centreDiff S (d p) ν y : ℂ) • H q x‖ ≤ κ * E := by
    rw [norm_smul, pow_succ, mul_mul_mul_comm]
    exact mul_le_mul hd₂ ((mul_norm_le_unitNorm ha.le q).trans hx) (by positivity) hκ
  rw [eqn, show 5 * (κ * E) = κ * E + κ * E + κ * E + κ * E + κ * E by ring]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_pos ha 3).le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ last
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_pos ha 3).le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (prod p y hyx hb)
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_pos ha 3).le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (prod p x hxx ((sq_mul_norm_gradU_le_unitNorm ha.le (p,q)).trans hx))
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_pos ha 3).le).trans ?_
  rw [mul_add]
  exact add_le_add (prod p y hyx hf) (prod ν y hyx hf)

/-- Commuting the cut-off through the covariant Maxwell operator.
The two first differences at each end of the bond suffice. The cut-off is one near the site, with any constant. -/
theorem centreCommutatorAt {κ : ℝ} (hU : IsGField G U) (hχ : IsCutoffAt S a κ χ x)
    (ha : 0 < a)
    (hH : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U H a y ≤ E) :
    a ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) U
      (D1 (S.spacing 0 : ℂ) U (scaleForm (fun y ↦ (χ y : ℂ)) H)) μ x -
      (χ x : ℂ) • Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U H) μ x‖ ≤ 30 * (κ * E) := by
  simp only [Ds2, ← sum_filter, filter_ne', Finset.smul_sum, ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_pos ha 3).le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g := fun _ ↦ 10 * (κ * E)) fun ν hν ↦ ?_).trans_eq ?_
  · have hn : ν ≠ μ := ne_of_mem_erase hν
    have bound (p q : Fin 4) : a ^ 3 * ‖Dbw (S.spacing 0 : ℂ) U ν
        (gradU (S.spacing 0 : ℂ) U (scaleForm (fun z ↦ (χ z : ℂ)) H) (p,q)) x -
        (χ x : ℂ) • Dbw (S.spacing 0 : ℂ) U ν (gradU (S.spacing 0 : ℂ) U H (p,q)) x‖ ≤ 5 * (κ * E) :=
      centreBackward (ν := ν) hU hχ ha (hH ν hn x (mem_insert_self _ _))
      (hH ν hn _ (mem_insert_of_mem (mem_singleton_self _))) p q
    have diff (A : Form1 N S.size) : D1 (S.spacing 0 : ℂ) U A ν μ =
        gradU (S.spacing 0 : ℂ) U A (ν,μ) - gradU (S.spacing 0 : ℂ) U A (μ,ν) := rfl
    rw [diff, diff H, Dbw_sub, Dbw_sub, smul_sub, sub_sub_sub_comm]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_pos ha 3).le).trans ?_
    rw [mul_add, show 10 * (κ * E) = 5 * (κ * E) + 5 * (κ * E) by ring]
    exact add_le_add (bound ν μ) (bound μ ν)
  · rw [sum_const, card_erase_of_mem (mem_univ μ), card_univ, Fintype.card_fin]
    norm_num
    ring

/-- Commuting the cut-off through the covariant Maxwell operator.
The two first differences at each end of the bond suffice. -/
theorem centreCommutator (hU : IsGField G U) (hχ : IsUnitCutoff S h 2 χ)
    (ha : 0 < a) (hah : a ≤ S.spacing h)
    (hH : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U H a y ≤ E) :
    a ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) U
      (D1 (S.spacing 0 : ℂ) U (scaleForm (fun y ↦ (χ y : ℂ)) H)) μ x -
      (χ x : ℂ) • Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U H) μ x‖ ≤ 60 * E := by
  exact (centreCommutatorAt hU (hχ.isCutoffAt ha.le hah x) ha hH).trans_eq (by ring)

private theorem centreRemainder [NeZero N] (hG : G.LieInput) (hc : G.carrier ≤ G.complexified)
    (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hl : ∀ b ∈ bondsIn X, H b.1 b.2 ∈ G.lie)
    (hb : (μ, x) ∈ innerBondsIn X)
    (hH : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U H a y ≤ E)
    (hp : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)),
      hs ((plaq U ν μ y : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ t * (S.spacing 0 / a) ^ 2)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / (48 * Real.sqrt N))
    (h₀ : 0 ≤ E) (hE : E ≤ 1 / (48 * Real.sqrt N)) :
    a ^ 3 * ‖currentRemainder (S.spacing 0 : ℂ) hG U H μ x‖ ≤ 512 * N * E := by
  have hs₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have ha' : 0 < a := hs₀.trans_le ha
  have hq : S.spacing 0 / a ≤ 1 := (div_le_one ha').2 ha
  have hn : ‖(S.spacing 0 : ℂ)‖ = S.spacing 0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs₀.le]
  have val {y : Site S.size} (hy : unitNorm U H a y ≤ E) (p : Fin 4) :
      ‖H p y‖ ≤ E / a := (le_div_iff₀' ha').2 ((mul_norm_le_unitNorm ha'.le p).trans hy)
  have nxt {y : Site S.size} (hy : unitNorm U H a y ≤ E) (p q : Fin 4) :
      ‖H q (y + unit _ p)‖ ≤ E / a :=
    (le_div_iff₀' ha').2 ((mul_norm_add_unit_le hU ha p q).trans hy)
  have grad {y : Site S.size} (hy : unitNorm U H a y ≤ E) (p q : Fin 4) :
      ‖Dfw (S.spacing 0 : ℂ) U p (H q) y‖ ≤ E / a ^ 2 :=
    (le_div_iff₀' (by positivity)).2 ((sq_mul_norm_gradU_le_unitNorm ha'.le (p,q)).trans hy)
  have ad {w : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : w ∈ G.carrier)
      (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad w Z‖ ≤ 2 * ‖Z‖ := by
    rw [G.opNorm_Ad hw]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  have key : ‖currentRemainder (S.spacing 0 : ℂ) hG U H μ x‖ ≤ 512 * N *
      ((E / a + S.spacing 0 * (E / a ^ 2)) *
        (E / a ^ 2 + (S.spacing 0)⁻¹ ^ 2 * (t * (S.spacing 0 / a) ^ 2)) + (E / a) ^ 3) := by
    have eq : S.spacing 0 * (E / a) = E * (S.spacing 0 / a) := by ring
    simpa only [hn] using norm_currentRemainder_le_on (a := (S.spacing 0 : ℂ)) (U := U)
      (A := H) (D := X) (μ := μ) (x := x) hG (Complex.ofReal_ne_zero.2 hs₀.ne')
      (fun b _ ↦ hc (hU b.1 b.2)) (fun b h ↦ G.lie_subset_lieC (hl b h)) hb
      (m₀ := E / a) (m₁ := E / a ^ 2) (h := t * (S.spacing 0 / a) ^ 2)
      (by positivity) (by positivity)
      ((mul_le_of_le_one_right ht (pow_le_one₀ (by positivity) hq)).trans ht')
      (by rw [hn, eq]; exact (mul_le_of_le_one_right h₀ hq).trans hE) hp
      (fun ν hν y hy ↦ ⟨val (hH ν hν y hy) ν, val (hH ν hν y hy) μ,
        nxt (hH ν hν y hy) ν μ, nxt (hH ν hν y hy) μ ν⟩)
      (fun ν _ y _ Z ↦ ⟨ad (hU ν y) Z, ad (hU μ y) Z⟩)
      (fun ν _ Z ↦ ad (G.carrier.inv_mem (hU ν (x - unit _ ν))) Z)
      (fun ν hν y hy ↦ ⟨grad (hH ν hν y hy) ν μ, grad (hH ν hν y hy) μ ν⟩)
      (fun ν hν ↦ grad (hH ν hν _ (mem_insert_of_mem (mem_singleton_self _))) ν ν)
  have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  have h48 : 1 / (48 * Real.sqrt N) ≤ 1 / 48 := by gcongr; linarith only [hN]
  refine (mul_le_mul_of_nonneg_left key (pow_pos ha' 3).le).trans ?_
  calc
    _ = 512 * N * ((E + S.spacing 0 / a * E) * (E + t) + E ^ 3) := by field_simp
    _ ≤ 512 * N * ((E + 1 * E) * (1 / 48 + 1 / 48) + E * (1 / 48) ^ 2) := by
      have he' : E ≤ 1 / 48 := hE.trans h48
      have ht'' : t ≤ 1 / 48 := ht'.trans h48
      rw [show E ^ 3 = E * E ^ 2 by ring]
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h₀]) (by positivity)

private theorem centreUnit {κ : ℝ} {y : Site S.size} (hχ : IsCutoffAt S a κ χ x) (hy : dinf y x ≤ 1) (ha : 0 ≤ a)
    (hH : unitNorm U H a y ≤ E) :
    unitNorm U (scaleForm (fun y ↦ (χ y : ℂ)) H) a y ≤ (1 + κ) * E := by
  exact (unitNorm_scaleForm_le_mul (S := S) (U := U) (φ := χ) (x := y) (c := H) ha
    (fun y ↦ by rw [abs_of_nonneg (hχ.mem_Icc y).1]; exact (hχ.mem_Icc y).2)
    (hχ.diff_le y hy)).trans (mul_le_mul_of_nonneg_left hH (add_nonneg zero_le_one (hχ.nonneg ha)))

/-- Convex combination of the endpoint currents on the transition,
up to a multiple of the comparison norm. The cut-off is one near the site, with any constant. -/
theorem centreCurrentMixAt {κ : ℝ} [NeZero N] (hG : G.LieInput) (hc : G.carrier ≤ G.complexified)
    (hU : IsGField G U) (hg : ∀ y, g y ∈ G.carrier)
    (hχ : IsCutoffAt S a κ χ x) (ha : S.spacing 0 ≤ a)
    (he : EqOnBondsIn X (V.gauge g⁻¹) (expMul (S.spacing 0 : ℂ) H U))
    (hl : ∀ b ∈ bondsIn X, H b.1 b.2 ∈ G.lie)
    (hb : (μ, x) ∈ innerBondsIn X)
    (hH : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U H a y ≤ E)
    (hp : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)),
      hs ((plaq U ν μ y : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ t * (S.spacing 0 / a) ^ 2)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / (48 * Real.sqrt N))
    (hE : (1 + κ) * E ≤ 1 / (48 * Real.sqrt N)) :
    a ^ 3 * ‖current (S.spacing 0 : ℂ) hG
      ((expMul (S.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ y : ℂ)) H) U).gauge g) μ x‖ ≤
      (1 - χ x) * (a ^ 3 * ‖current (S.spacing 0 : ℂ) hG U μ x‖) +
      χ x * (a ^ 3 * ‖current (S.spacing 0 : ℂ) hG V μ x‖) + (30 * κ + 512 * N * (2 + κ)) * E := by
  let A := scaleForm (fun y ↦ (χ y : ℂ)) H
  let J := fun W : Config N S.size ↦ current (S.spacing 0 : ℂ) hG W μ x
  let W := fun B : Form1 N S.size ↦ expMul (S.spacing 0 : ℂ) B U
  let R := fun B : Form1 N S.size ↦ currentRemainder (S.spacing 0 : ℂ) hG U B μ x
  let D := fun B : Form1 N S.size ↦ Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U B) μ x
  have ha' : 0 < a := (S.spacing_pos 0).trans_le ha
  obtain ⟨ν₀, hn⟩ : ∃ ν₀ : Fin 4, ν₀ ≠ μ := exists_ne μ
  have h₀ : 0 ≤ E := (unitNorm_nonneg ha'.le).trans (hH ν₀ hn x (mem_insert_self _ _))
  have hκ : 0 ≤ κ := hχ.nonneg ha'.le
  have hnear (ν : Fin 4) (y : Site S.size) (hy : y ∈ ({x, x - unit _ ν} : Finset (Site S.size))) : dinf y x ≤ 1 := by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [dinf_self]; exact zero_le_one
    · rw [Finset.mem_singleton.1 hy, dinf_comm]; exact dinf_self_sub_unit x ν
  have hR : a ^ 3 * ‖R H‖ ≤ 512 * N * E :=
    centreRemainder hG hc hU ha hl hb hH hp ht ht' h₀ (by linarith only [h₀, hE, mul_nonneg hκ h₀])
  have hA : a ^ 3 * ‖R A‖ ≤ 512 * N * ((1 + κ) * E) :=
    centreRemainder (H := A) hG hc hU ha (fun b h ↦ G.smul_mem_lie (hl b h) (χ b.2)) hb
      (fun ν hν y hy ↦ centreUnit hχ (hnear ν y hy) ha'.le (hH ν hν y hy)) hp ht ht' (by positivity) hE
  have hD : a ^ 3 * ‖D A - (χ x : ℂ) • D H‖ ≤ 30 * (κ * E) :=
    centreCommutatorAt hU hχ ha' hH
  have hj (W' : Config N S.size) {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      (hw : ∀ y, w y ∈ G.carrier) : ‖J (W'.gauge w)‖ = ‖J W'‖ := by
    unfold J
    rw [current_gauge_of_mem_carrier _ hG W' hw]
    exact G.opNorm_Ad (hw x) _
  have hj' : ‖J (W H)‖ = ‖J V‖ := by
    rw [← hj V (w := g⁻¹) (fun y ↦ G.carrier.inv_mem (hg y))]
    exact congrArg norm (current_congr_of_eqOnBondsIn _ hG he (b := (μ,x)) hb).symm
  have eq : J (W A) = (((1 - χ x : ℝ) : ℂ) • J U + (χ x : ℂ) • J (W H)) +
      (D A - (χ x : ℂ) • D H) + R A - (χ x : ℂ) • R H := by
    have form (B) : R B = J (W B) - J U - D B := rfl
    rw [form, form, Complex.ofReal_sub, Complex.ofReal_one]
    module
  change a ^ 3 * ‖J ((W A).gauge g)‖ ≤ _
  rw [hj _ hg, eq]
  have add (M M' : Matrix (Fin N) (Fin N) ℂ) :
      a ^ 3 * ‖M + M'‖ ≤ a ^ 3 * ‖M‖ + a ^ 3 * ‖M'‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_pos ha' 3).le
  have sub (M M' : Matrix (Fin N) (Fin N) ℂ) :
      a ^ 3 * ‖M - M'‖ ≤ a ^ 3 * ‖M‖ + a ^ 3 * ‖M'‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_pos ha' 3).le
  refine ((sub _ _).trans (add_le_add ((add _ _).trans (add_le_add
    ((add _ _).trans (add_le_add (add _ _) hD)) hA)) le_rfl)).trans ?_
  rw [norm_smul, norm_smul, norm_smul, hj', Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (hχ.mem_Icc x).1, Real.norm_of_nonneg (sub_nonneg.2 (hχ.mem_Icc x).2)]
  have hR' : a ^ 3 * (χ x * ‖R H‖) ≤ 512 * N * E :=
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hχ.mem_Icc x).2)
      (pow_pos ha' 3).le).trans hR
  change _ ≤ (1 - χ x) * (a ^ 3 * ‖J U‖) + χ x * (a ^ 3 * ‖J V‖) + (30 * κ + 512 * ↑N * (2 + κ)) * E
  linarith only [hR']

/-- Convex combination of the endpoint currents on the transition,
up to a multiple of the comparison norm. -/
theorem centreCurrentMix [NeZero N] (hG : G.LieInput) (hc : G.carrier ≤ G.complexified)
    (hU : IsGField G U) (hg : ∀ y, g y ∈ G.carrier)
    (hχ : IsUnitCutoff S h 2 χ) (ha : S.spacing 0 ≤ a) (hah : a ≤ S.spacing h)
    (he : EqOnBondsIn X (V.gauge g⁻¹) (expMul (S.spacing 0 : ℂ) H U))
    (hl : ∀ b ∈ bondsIn X, H b.1 b.2 ∈ G.lie)
    (hb : (μ, x) ∈ innerBondsIn X)
    (hH : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U H a y ≤ E)
    (hp : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)),
      hs ((plaq U ν μ y : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ t * (S.spacing 0 / a) ^ 2)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / (48 * Real.sqrt N))
    (hE : 3 * E ≤ 1 / (48 * Real.sqrt N)) :
    a ^ 3 * ‖current (S.spacing 0 : ℂ) hG
      ((expMul (S.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ y : ℂ)) H) U).gauge g) μ x‖ ≤
      (1 - χ x) * (a ^ 3 * ‖current (S.spacing 0 : ℂ) hG U μ x‖) +
      χ x * (a ^ 3 * ‖current (S.spacing 0 : ℂ) hG V μ x‖) + (60 + 2048 * N) * E := by
  have ha' : 0 < a := (S.spacing_pos 0).trans_le ha
  exact (centreCurrentMixAt hG hc hU hg (hχ.isCutoffAt ha'.le hah x) ha he hl hb hH hp ht ht' ((by ring : (1 + 2) * E = 3 * E).trans_le hE)).trans_eq (by ring)

/-- The plaquette estimate retains the original plaquette with coefficient one. -/
theorem centrePlaquetteAt {κ : ℝ} [NeZero N] (hU : IsGField G U) (hg : g x ∈ G.carrier)
    (hχ : IsCutoffAt S a κ χ x) (ha : S.spacing 0 ≤ a)
    (hH : unitNorm U H a x ≤ E)
    (hp : hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ t * (S.spacing 0 / a) ^ 2)
    (ht₀ : 0 ≤ t) (ht : Real.sqrt N * t ≤ 1 / 512) (hE : (1 + κ) * E ≤ 1 / 512) :
    hs ((plaq ((expMul (S.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ y : ℂ)) H) U).gauge g)
      μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
      hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) + 10 * ((1 + κ) * E) * (S.spacing 0 / a) ^ 2 := by
  rw [hs_plaq_gauge_sub_one hg]
  let A := scaleForm (fun y ↦ (χ y : ℂ)) H
  have ha' : 0 ≤ a := (S.spacing_pos 0).le.trans ha
  have hA : unitNorm U A a x ≤ (1 + κ) * E := centreUnit hχ (by rw [dinf_self]; exact zero_le_one) ha' hH
  have val (p) : a * ‖A p x‖ ≤ (1 + κ) * E := (mul_norm_le_unitNorm ha' p).trans hA
  have nxt (p q) : a * ‖A q (x + unit _ p)‖ ≤ (1 + κ) * E := (mul_norm_add_unit_le hU ha p q).trans hA
  have grad (p q) : a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U A (p,q) x‖ ≤ (1 + κ) * E :=
    (sq_mul_norm_gradU_le_unitNorm ha' (p,q)).trans hA
  have eq : MovedPlaquette.move U A (S.spacing 0) = expMul (S.spacing 0 : ℂ) A U := by
    funext κ y
    simp only [MovedPlaquette.move, expMul, mul_smul]
  have est : hs ((plaq (MovedPlaquette.move U A (S.spacing 0)) μ ν x :
      Matrix (Fin N) (Fin N) ℂ) - (plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ)) ≤
      10 * ((1 + κ) * E) * (S.spacing 0 / a) ^ 2 := by
    exact And.elim LE.le.trans (MovedPlaquette.moved_plaquette G (Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
      U hU A μ ν x (S.spacing_pos 0) ha ht₀ ((unitNorm_nonneg ha').trans hA) hp (val μ)
      (nxt μ ν) (nxt ν μ) (val ν) (grad μ ν) (grad ν μ) ht hE)
  rw [eq] at est
  rw [add_comm]
  exact (le_of_eq_of_le (congrArg hs (sub_add_sub_cancel _ _ _).symm)
    (hs_add_le _ _)).trans (add_le_add est le_rfl)

/-- The plaquette estimate retains the original plaquette with coefficient one. -/
theorem centrePlaquette [NeZero N] (hU : IsGField G U) (hg : g x ∈ G.carrier)
    (hχ : IsUnitCutoff S h 2 χ) (ha : S.spacing 0 ≤ a) (hah : a ≤ S.spacing h)
    (hH : unitNorm U H a x ≤ E)
    (hp : hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ t * (S.spacing 0 / a) ^ 2)
    (ht₀ : 0 ≤ t) (ht : Real.sqrt N * t ≤ 1 / 512) (hE : 3 * E ≤ 1 / 512) :
    hs ((plaq ((expMul (S.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ y : ℂ)) H) U).gauge g)
      μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
      hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) + 30 * E * (S.spacing 0 / a) ^ 2 := by
  have ha' : 0 ≤ a := (S.spacing_pos 0).le.trans ha
  exact (centrePlaquetteAt hU hg (hχ.isCutoffAt ha' hah x) ha hH hp ht₀ ht ((by ring : (1 + 2) * E = 3 * E).trans_le hE)).trans_eq (by ring)

/-- Continuation of the third centre. At a site of the inner region use
the centre directly, since the comparison need only hold outside. -/
def centreContinuation (S : Scales) (U V : Config N S.size) (χ : Site S.size → ℝ)
    (g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (H : Form1 N S.size) : Config N S.size :=
  fun μ x ↦ if χ x = 1 then V μ x else
    ((expMul (S.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ y : ℂ)) H) U).gauge g) μ x

/-- On the exterior the continuation is the original gauge field on
each bond with both ends outside the support of the transformation. -/
theorem centreExterior {Y : Finset (Site S.size)}
    (hg : ∀ y ∉ Y, g y = 1) (hz : ∀ y ∉ Y, χ y = 0) :
    EqOnBondsIn Yᶜ (centreContinuation S U V χ g H) U := by
  intro d hd
  simp only [centreContinuation, Config.gauge, expMul, scaleForm_apply,
    hz d.2 (mem_compl.1 (mem_bondsIn.1 hd).1), hg d.2 (mem_compl.1 (mem_bondsIn.1 hd).1),
    hg _ (mem_compl.1 (mem_bondsIn.1 hd).2), zero_ne_one, ite_false, Complex.ofReal_zero,
    zero_smul, smul_zero, expU_zero, one_mul, inv_one, mul_one]

/-- The cut-off exists with a full unit left before the complement. -/
theorem centreCutoff (S : Scales) (n : ℕ) (X Y : Finset (Site S.size))
    (hXY : siteNbhd X (1 + 5 * S.L ^ n) ⊆ Y) :
    ∃ χ, IsUnitCutoff S n 2 χ ∧ (∀ y ∈ siteNbhd X 1, χ y = 1) ∧
      (∀ x, x ∈ siteNbhd X (2 + 4 * S.L ^ n) ∨ ∀ y ∈ siteNbhd {x} 1, χ y = 0) ∧
      ∀ y, χ y ≠ 0 → siteNbhd {y} (S.L ^ n) ⊆ Y := by
  obtain ⟨χ, hχ⟩ : ∃ χ, IsSiteCutoff S n 1 (1 + 4 * S.L ^ n) X χ :=
    exists_isSiteCutoff S n X le_rfl
  refine ⟨χ, hχ.isUnitCutoff, hχ.eq_one, ?_, fun y hy ↦ ?_⟩
  · intro x
    refine or_iff_not_imp_left.2 fun hx y hy ↦ hχ.eq_zero y fun h ↦ hx ?_
    have hxy : dinf x y ≤ 1 := by
      rw [Blocks.dinf_comm]
      simpa only [mem_siteNbhd, mem_singleton, exists_eq_left] using hy
    exact siteNbhd_mono (Subset.refl X) (by omega : 1 + 4 * S.L ^ n + 1 ≤ 2 + 4 * S.L ^ n)
      (siteNbhd_siteNbhd_subset X _ _ (mem_siteNbhd.2 ⟨y,h,hxy⟩))
  have hm : y ∈ siteNbhd X (1 + 4 * S.L ^ n) := by
    by_contra hn
    exact hy (hχ.eq_zero y hn)
  exact (siteNbhd_mono (singleton_subset_iff.2 hm) le_rfl).trans
    ((siteNbhd_siteNbhd_subset X _ _).trans ((siteNbhd_mono (Subset.refl X)
      (by omega)).trans hXY))

/-- Reality and agreement on all bonds and all observables read at `D_*`. -/
theorem centreRead (hG : G.LieInput) (hU : IsGField G U) (hV : IsGField G V)
    (hg : ∀ y, g y ∈ G.carrier)
    (hl : ∀ y, χ y ≠ 0 → χ y ≠ 1 → ∀ μ, H μ y ∈ G.lie)
    (hone : ∀ y ∈ siteNbhd X 1, χ y = 1) :
    let W := centreContinuation S U V χ g H
    IsGField G W ∧ EqOnBondsIn X W V ∧ ∀ x ∈ X, ∀ μ,
      (∀ ν, plaq W μ ν x = plaq V μ ν x) ∧
      current (S.spacing 0 : ℂ) hG W μ x = current (S.spacing 0 : ℂ) hG V μ x := by
  intro W
  have eq : EqOnBondsIn (siteNbhd X 1) W V := fun d hd ↦
    ite_eq_left (hone _ (mem_bondsIn.1 hd).1)
  refine ⟨?_, eq.mono (subset_siteNbhd X 1), fun x hx μ ↦ ⟨fun ν ↦ ?_,
    current_congr_of_eqOnBondsIn _ hG eq (b := (μ,x)) (mk_mem_innerBondsIn_siteNbhd hx μ)⟩⟩
  · intro μ x
    by_cases hx : χ x = 1
    · simpa only [W, centreContinuation, ite_eq_left hx] using hV μ x
    have hf : (χ x : ℂ) • H μ x ∈ G.lie := by
      by_cases h : χ x = 0
      · simpa only [h, Complex.ofReal_zero, zero_smul] using G.zero_mem_lie
      exact G.smul_mem_lie (hl x h hx μ) (χ x)
    simp only [W, centreContinuation, ite_eq_right hx, Config.gauge, expMul, scaleForm_apply]
    exact G.carrier.mul_mem (G.carrier.mul_mem (hg x)
      (G.carrier.mul_mem (hf.2 (S.spacing 0)) (hU μ x))) (G.carrier.inv_mem (hg _))
  · by_cases hn : μ = ν
    · subst ν
      rw [LatticePaths.plaq_self, LatticePaths.plaq_self]
    exact plaq_congr_of_bondsIn eq (plaqCorners_subset_siteNbhd hn hx
      (mem_plaqCorners_self _ _ _))

/-- The two bounds of `lem:third-gauge-regular` in an assigned unit.
The plaquette is read at its starting site and the current at the bond. -/
def centreRegularAt (hG : G.LieInput) (S : Scales) (U : Config N S.size)
    (x : Site S.size) (i : ℕ) (r K : ℝ) : Prop :=
  (∀ μ ν, μ ≠ ν → hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
    r * (S.spacing 0 / S.spacing i) ^ 2) ∧
  ∀ μ, S.spacing i ^ 3 * ‖current (S.spacing 0 : ℂ) hG U μ x‖ ≤ K * r

private theorem centreTransfer {i : ℕ} {r K : ℝ}
    (he : EqOnBondsIn (siteNbhd {x} 1) U V) (hv : centreRegularAt hG S V x i r K) :
    centreRegularAt hG S U x i r K := by
  constructor
  · intro μ ν hn
    rw [plaq_congr_of_bondsIn he (plaqCorners_subset_siteNbhd hn (mem_singleton_self x)
      (mem_plaqCorners_self _ _ _))]
    exact hv.1 μ ν hn
  · intro μ
    rw [current_congr_of_eqOnBondsIn _ hG he (b := (μ,x))
      (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ)]
    exact hv.2 μ

private theorem centreScaled {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D₀ : DomainSeq S e he R) {i m : ℕ} (him : i ≤ m) {r K : ℝ}
    (hv : centreRegularAt hG S U x m r K) :
    centreRegularAt hG S U x i (S.spacing i / S.spacing m * r) K := by
  have hm : 0 < S.spacing m := S.spacing_pos m
  have hi : 0 < S.spacing i := S.spacing_pos i
  have h₀ : 0 < S.spacing 0 := S.spacing_pos 0
  constructor
  · intro μ ν hn
    have hr : 0 ≤ r := nonneg_of_mul_nonneg_left
      ((Real.sqrt_nonneg _).trans (hv.1 μ ν hn)) (by positivity)
    refine (hv.1 μ ν hn).trans ?_
    calc
      _ = (S.spacing i / S.spacing m) ^ 2 * r * (S.spacing 0 / S.spacing i) ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_of_le_one (by positivity) ((div_le_one hm).2 (S.spacing_monotone him))
          (by decide : 2 ≠ 0)) hr) (sq_nonneg _)
  · intro μ
    rw [mul_left_comm]
    have h : Lattices.sp D₀.toSeqDom.L D₀.toSeqDom.k m ^ 3 *
        ‖current (S.spacing 0 : ℂ) hG U μ x‖ ≤ K * r := by
      rw [D₀.sp_toSeqDom]
      exact hv.2 μ
    simpa only [D₀.sp_toSeqDom] using sp_pow_mul_le_of_le (S := D₀.toSeqDom)
      him (by decide : 3 ≠ 0) (norm_nonneg _) h

/-- Global estimate in the full domains of the label. The three alternatives
distinguish the plateau, the exterior and the transition at a site. -/
theorem centreLayerBound [NeZero N] (hG : G.LieInput) (hc : G.carrier ≤ G.complexified)
    {e R : ℕ} {he : e ≤ S.mT} [NeZero R] (D₀ : DomainSeq S e he R)
    (hL : 28 ≤ S.L) {θ b K C : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1 / 4) (hK : 1 ≤ K) (hC : 2 * C ≤ K)
    {n : ℕ} {Ω : ℕ → Finset (Site S.size)} {r α : ℕ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hgr : RadiusGrowth r)
    (hU : IsGField G U) (hg : ∀ y, g y ∈ G.carrier)
    (hχ : IsUnitCutoff S n 2 χ)
    (hα : ∀ i ≤ n, 0 ≤ α i ∧ α i ≤ layerFactorPlus θ b n i * r i)
    (hsite : ∀ i ≤ n, ∀ x ∈ Ω i, let Z := siteNbhd {x} 1
      ((∀ y ∈ Z, χ y = 1) ∧ centreRegularAt hG S V x i (α i) C) ∨
      ∃ m, i ≤ m ∧ centreRegularAt hG S U x m (θ * layerFactor b n m * r m) K ∧
       ((∀ y ∈ Z, χ y = 0) ∨
        (centreRegularAt hG S V x i (α i) C ∧
         EqOnBondsIn Z (V.gauge g⁻¹) (expMul (S.spacing 0 : ℂ) H U) ∧
         (∀ d ∈ bondsIn Z, H d.1 d.2 ∈ G.lie) ∧
         ∃ E t : ℝ, (∀ y ∈ Z, unitNorm U H (S.spacing i) y ≤ E) ∧
           (∀ y ∈ Z, ∀ μ ν, μ ≠ ν → hs ((plaq U μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
             t * (S.spacing 0 / S.spacing i) ^ 2) ∧
           0 ≤ t ∧ Real.sqrt N * t ≤ 1 / 512 ∧ t ≤ 1 / (48 * Real.sqrt N) ∧
           3 * E ≤ 1 / 512 ∧ 3 * E ≤ 1 / (48 * Real.sqrt N) ∧
           2 * ((60 + 2048 * N) * E) ≤ min (b * θ / 2) ((1 - θ) * (1 - b)) *
             (if i = m then 2⁻¹ ^ (n - i) else 1) * r i))) :
    ∀ i ≤ n, ∀ x ∈ Ω i, centreRegularAt hG S (centreContinuation S U V χ g H)
      x i (layerFactorPlus θ b n i * r i) K := by
  have hL' : 28 ≤ D₀.toSeqDom.L := hL
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  intro i hi x hx
  let Z := siteNbhd {x} 1
  let a := S.spacing i
  let B := layerFactorPlus θ b n i * r i
  have hB : 0 ≤ B := (hα i hi).1.trans (hα i hi).2
  have hCB : C * α i ≤ K * B / 2 := by
    have le : 2 * C * α i ≤ K * B := mul_le_mul hC (hα i hi).2 (hα i hi).1 hK₀
    linarith only [le]
  rcases hsite i hi x hx with ⟨hone,hv⟩ | ⟨m, him, hu, hcase⟩
  · refine centreTransfer (V := V) (fun d hd ↦ ite_eq_left (hone _ (mem_bondsIn.1 hd).1)) ?_
    exact ⟨fun μ ν hn ↦ (hv.1 μ ν hn).trans
      (mul_le_mul_of_nonneg_right (hα i hi).2 (sq_nonneg _)),
      fun μ ↦ (hv.2 μ).trans (hCB.trans (half_le_self (mul_nonneg hK₀ hB)))⟩
  let A := a / S.spacing m * (θ * layerFactor b n m * r m)
  let δ := min (b * θ / 2) ((1 - θ) * (1 - b)) *
    (if i = m then 2⁻¹ ^ (n - i) else 1) * r i
  have hδ : 0 ≤ δ := mul_nonneg (mul_nonneg
    (le_min (by positivity) (mul_nonneg (sub_nonneg.2 hθ') (by linarith only [hb'])))
    (by split <;> positivity)) (hr i)
  have hA : 0 ≤ A := mul_nonneg (div_nonneg (S.spacing_pos i).le (S.spacing_pos m).le)
    (mul_nonneg (mul_nonneg hθ (layerFactor_nonneg (by linarith only [hb'] : b ≤ 1) n m)) (hr m))
  have hab : A + δ ≤ B := by
    have le : Lattices.sp D₀.toSeqDom.L D₀.toSeqDom.k i /
        Lattices.sp D₀.toSeqDom.L D₀.toSeqDom.k m * (θ * layerFactor b n m * r m) + δ ≤
        (if n < n then θ * layerFactor b n i else layerFactorPlus θ b n i) * r i :=
      layerFactor_mul_add_le (S := D₀.toSeqDom) (n := n) (j := n) (i := i) (m := m)
        (r := r) (t := δ) hL' hθ hθ' hb hb' hi le_rfl him hr hgr
        (fun eq ↦ by simp only [δ, eq, ite_true, le_refl])
        (fun lt ↦ by simp only [δ, ite_eq_right lt.ne, mul_one, le_refl])
    rw [D₀.sp_toSeqDom, D₀.sp_toSeqDom, ite_eq_right (lt_irrefl _)] at le
    exact le
  have hu' : centreRegularAt hG S U x i A K := centreScaled D₀ him hu
  rcases hcase with hz | ⟨hv, he, hl, E, t, hH, hp, ht, htN, ht', hE, hE', hpay⟩
  · have hab' : A ≤ B := (le_add_of_nonneg_right hδ).trans hab
    refine centreTransfer (V := U.gauge g) ?_ ⟨?_, ?_⟩
    · intro d hd
      simp only [centreContinuation, hz d.2 (mem_bondsIn.1 hd).1, zero_ne_one,
        ite_false, Config.gauge, expMul, scaleForm_apply, Complex.ofReal_zero, zero_smul,
        smul_zero, expU_zero, one_mul]
    · intro μ ν hn
      rw [hs_plaq_gauge_sub_one (hg x)]
      exact (hu'.1 μ ν hn).trans (mul_le_mul_of_nonneg_right hab' (sq_nonneg _))
    · intro μ
      rw [current_gauge_of_mem_carrier _ hG U hg, AdF1, G.opNorm_Ad (hg x)]
      exact (hu'.2 μ).trans (mul_le_mul_of_nonneg_left hab' hK₀)
  let W := (expMul (S.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ y : ℂ)) H) U).gauge g
  have hxZ : x ∈ Z := subset_siteNbhd _ _ (mem_singleton_self _)
  have h₀ : 0 ≤ E := (unitNorm_nonneg (S.spacing_pos i).le).trans (hH x hxZ)
  have hcost : (60 + 2048 * N) * E ≤ δ / 2 := by
    change 2 * ((60 + 2048 * N) * E) ≤ δ at hpay
    linarith only [hpay]
  have ha : S.spacing 0 ≤ a := S.spacing_monotone (Nat.zero_le i)
  have hah : a ≤ S.spacing n := S.spacing_monotone hi
  refine centreTransfer (V := W) ?_ ⟨?_, ?_⟩
  · intro d hd
    by_cases hy : χ d.2 = 1
    · rw [centreContinuation, ite_eq_left hy]
      have eq : expMul (S.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ y : ℂ)) H) U d.1 d.2 =
          V.gauge g⁻¹ d.1 d.2 := by
        rw [he d hd]
        simp only [expMul, scaleForm_apply, hy, Complex.ofReal_one, one_smul]
      unfold W
      rw [Config.gauge, eq, Config.gauge]
      simp [mul_assoc]
    exact ite_eq_right hy
  · intro μ ν hn
    have h30 : 30 * E ≤ δ := (mul_le_mul_of_nonneg_right
      (by linarith only [Nat.cast_nonneg (α := ℝ) N] : (30 : ℝ) ≤ 60 + 2048 * N) h₀).trans
        (hcost.trans (half_le_self hδ))
    refine (centrePlaquette (g := g) hU (hg x) hχ ha hah (hH x hxZ)
      (hp x hxZ μ ν hn) ht htN hE).trans ?_
    exact (add_le_add (hu'.1 μ ν hn) (mul_le_mul_of_nonneg_right h30 (sq_nonneg _))).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hab (sq_nonneg _))
  · intro μ
    have hy (ν : Fin 4) (y : Site S.size) (h : y ∈ ({x, x - unit _ ν} : Finset (Site S.size))) :
        y ∈ Z := by
      rcases mem_insert.1 h with rfl | h
      · exact hxZ
      rw [mem_singleton.1 h]
      exact mem_siteNbhd.2 ⟨x, mem_singleton_self x, dinf_sub_unit x ν⟩
    refine (centreCurrentMix hG hc hU hg hχ ha hah he hl
      (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ)
      (fun ν _ y h ↦ hH y (hy ν y h)) (fun ν hn y h ↦ hp y (hy ν y h) ν μ hn)
      ht ht' hE').trans ?_
    have h1 : K * A ≤ K * B - δ / 2 := by
      have h2 : δ ≤ K * δ := le_mul_of_one_le_left hδ hK
      linarith only [mul_le_mul_of_nonneg_left hab hK₀, h2, hδ]
    have h2 : C * α i ≤ K * B - δ / 2 := by
      linarith only [hCB, hab, hA, le_mul_of_one_le_left hB hK]
    refine (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left ((hu'.2 μ).trans h1) (sub_nonneg.2 (hχ.mem_Icc x).2))
      (mul_le_mul_of_nonneg_left ((hv.2 μ).trans h2) (hχ.mem_Icc x).1)) hcost).trans_eq ?_
    change _ = K * B
    ring

end CoreLean.WilsonLoop
