import CoreLean.PairDirichletScalarResponse

/-! Weighted control of the gauge function and current vertex on the supported domain. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators
open PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "a₀" => SequenceAverages.a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a₀ * aB S y)
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "Gp[" hG "," V "," ΩD "]" =>
  Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
local notation "PD[" hG "," V "," ΩD "]" =>
  PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
set_option quotPrecheck false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, fun W => LogM (W : Mat), V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

private theorem scalar_pi_mem {G : GaugeGroup N} (hG : G.LieInput) (D : Set Fine) (f : Form) (x : Fine) :
    piF0 hG D f x ∈ G.lieC := by
  by_cases hx : x ∈ D
  · rw [show piF0 hG D f x = piProj hG (f x) by simp [piF0, hx]]
    exact proj_mem hG _
  · rw [show piF0 hG D f x = 0 by simp [piF0, hx]]
    exact (GaugeGroup.lieCSubmodule hG).zero_mem

private theorem scalar_green_mem {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (f : Form) (x : Fine) :
    Gp S hG d.inN d.log d.U d.aa d.ΩD f x ∈ G.lieC := by
  rw [← (Gp_supp S hG d.U d.aa d.ΩD d.inN d.log f).1]
  exact scalar_pi_mem hG d.ΩD _ x

private theorem scalar_Dfw_mem {G : GaugeGroup N} (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S)) (hV : ∀ i x, V i x ∈ G.complexified)
    (f : Form) (hf : ∀ x, f x ∈ G.lieC) (i : Fin 4) (x : Fine) :
    Dfw (a₀ : ℂ) V i f x ∈ G.lieC :=
  (GaugeGroup.lieCSubmodule hG).smul_mem _ ((GaugeGroup.lieCSubmodule hG).sub_mem
    (GaugeGroup.Ad_mem_lieC hG (hV i x) (hf _)) (hf x))

set_option maxHeartbeats 3000000 in
-- The supported projection preserves the divergence order before applying the scalar inverse.
/-- The gauge function gains two orders from a weighted divergence
source. Its value has order zero and its signed gradient has order
minus one. -/
theorem retained_dirichlet_gauge_weighted_pointwise {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c M : ℝ}
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hB₀ : 0 ≤ B₀) (y base : Bp S) (x : Fine) (hx : x ∈ block[y])
    (A J : Fin 4 → Form) (hM : 0 ≤ M)
    (hD : ∀ z, Ds1L (a₀ : ℂ) V A z ∈ G.lieC)
    (hDw : ∀ (p : Bp S) z, z ∈ block[p] →
      weight[ρ,p,base] * ‖Ds1L (a₀ : ℂ) V A z‖ ≤ spacing[p] ^ (-2 : ℤ) * M) :
    let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    let l := dirichletGaugeFunction S hG data[V,J,ΩD] A
    weight[ρ,y,base] * ‖l x‖ ≤ B * (1 + B) * M ∧
      ∀ b κ, weight[ρ,y,base] * ‖physicalScalarDifference S V b κ l x‖ ≤
        spacing[y] ^ (-1 : ℤ) * (B * (1 + B) * M) := by
  intro B l
  let d := data[V,J,ΩD]
  let t := Ds1L (a₀ : ℂ) V A
  let P := PD[hG,V,ΩD]
  let v := RsD S hG d.inN d.log d.U d.aa d.ΩD t
  have hV : v = piF0 hG d.ΩD t - P t := rfl
  have hPLie (z : Fine) : P t z ∈ G.lieC := scalar_green_mem hG d _ z
  have hVL (z : Fine) : v z ∈ G.lieC := by
    rw [hV, Pi.sub_apply]
    exact (GaugeGroup.lieCSubmodule hG).sub_mem (scalar_pi_mem hG d.ΩD t z) (hPLie z)
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum y)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hρr' : ρ ≤ r / 8 := hρr.trans (by linarith)
  have hScale' : 4 * Real.log S.L ≤ (r / 8) * RM := hScale.trans
    (mul_le_mul_of_nonneg_right (by linarith) S.RMS_pos.le)
  have hSum' : (∑ q : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y q))) ≤ c := by
    refine (Finset.sum_le_sum fun q _ => ?_).trans (hSum y)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S y q)))
  have hrpowTwo (a : ℝ) : a ^ (-2 : ℝ) = a ^ (-2 : ℤ) := by
    rw [← Real.rpow_intCast]
    norm_num
  have hTw (p : Bp S) (z : Fine) (hz : z ∈ block[p]) :
      weight[ρ,p,base] * ‖t z‖ ≤ spacing[p] ^ (-2 : ℝ) * M := by
    rw [hrpowTwo]
    exact hDw p z hz
  have hVw (p : Bp S) (z : Fine) (hz : z ∈ block[p]) :
      weight[ρ,p,base] * ‖v z‖ ≤ spacing[p] ^ (-2 : ℝ) * ((1 + B) * M) := by
    have hp := (retained_scalar_projection_weighted_pointwise hG hProp.projection
      hρ hρr hScale (by norm_num : |(-2 : ℝ)| ≤ 4) hB₀ p base z hz (hSum p) t hM hD hTw).1
    have hPi : ‖piF0 hG d.ΩD t z‖ ≤ ‖t z‖ := by
      by_cases hzD : z ∈ d.ΩD
      · rw [show piF0 hG d.ΩD t z = piProj hG (t z) by simp [piF0, hzD],
          RelativeAverage.piProj_self hG (hD z)]
      · rw [show piF0 hG d.ΩD t z = 0 by simp [piF0, hzD], norm_zero]
        exact norm_nonneg _
    rw [hV, Pi.sub_apply]
    calc
      _ ≤ weight[ρ,p,base] * (‖piF0 hG d.ΩD t z‖ + ‖P t z‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
      _ ≤ weight[ρ,p,base] * (‖t z‖ + ‖P t z‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hPi (le_refl (‖P t z‖))) (Real.exp_pos _).le
      _ = weight[ρ,p,base] * ‖t z‖ + weight[ρ,p,base] * ‖P t z‖ := by ring
      _ ≤ _ := (add_le_add (hTw p z hz) hp).trans_eq (by dsimp only [B]; ring)
  obtain ⟨hValue, hGrad⟩ := retained_scalar_plain_weighted_pointwise hG hProp.scalar
    hρ hρr' hScale' (by norm_num : |(-2 : ℝ)| ≤ 4) hB₀ y base x hx hSum' v
    (mul_nonneg (by positivity) hM) hVL hVw
  rw [show (-2 : ℝ) + 2 = 0 by norm_num, Real.rpow_zero, mul_one] at hValue
  refine ⟨hValue.trans_eq (by dsimp only [B]; ring), fun b κ => ?_⟩
  have h := hGrad b κ
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one] at h
  exact h.trans_eq (by dsimp only [B]; rw [zpow_neg_one]; ring)

set_option maxHeartbeats 2500000 in
-- The backward stencil is the transported forward difference at the neighboring site.
/-- A weighted forward gradient of order minus two controls the
divergence with the same order. The factor pays for the neighboring
determining blocks and the one-bond transport. -/
theorem retained_dirichlet_divergence_of_forward_bounds {G : GaugeGroup N} (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S)) (base : Bp S) (A : Fin 4 → Form)
    {ρ C M : ℝ} (hρ : 0 ≤ ρ) (hC : 1 ≤ C) (hM : 0 ≤ M)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y C)
    (hV : ∀ i x, V i x ∈ G.complexified) (hA : ∀ i x, A i x ∈ G.lieC)
    (hForward : ∀ (p : Bp S) i x, x ∈ block[p] →
      weight[ρ,p,base] * ‖Dfw (a₀ : ℂ) V i (A i) x‖ ≤ spacing[p] ^ (-2 : ℤ) * M) :
    (∀ x, Ds1L (a₀ : ℂ) V A x ∈ G.lieC) ∧
    ∀ (y : Bp S) x, x ∈ block[y] →
      let ε := Real.log S.L / RM
      weight[ρ,y,base] * ‖Ds1L (a₀ : ℂ) V A x‖ ≤
        spacing[y] ^ (-2 : ℤ) * (4 * C * (S.L : ℝ)^2 * Real.exp ((2 * ε + ρ) * (S.L + 4)) * M) := by
  let Lie := GaugeGroup.lieCSubmodule hG
  constructor
  · intro x
    change (∑ i, Dbw (a₀ : ℂ) V i (A i) x) ∈ Lie
    refine Lie.sum_mem fun i _ => ?_
    rw [Dbw_eq_neg_Ad_Dfw]
    exact Lie.neg_mem (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hV i (x - unit _ i)))
      (scalar_Dfw_mem hG V hV (A i) (hA i) i (x - unit _ i)))
  intro y x hx ε
  let w (p : Bp S) := weight[ρ,p,base]
  let K := C * (S.L : ℝ)^2 * Real.exp ((2 * ε + ρ) * (S.L + 4)) * M
  let centre (z : Fine) : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  have hcy : centre x = y := Subtype.ext (bc_of_mem_blk S.toDomSeq y.2 hx)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε : 0 ≤ ε := div_nonneg (Real.log_nonneg hL) S.RMS_pos.le
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hR : 1 ≤ S.R * S.L ^ S.mM := Nat.mul_pos S.one_le_R (pow_pos S.Lpos _)
  have hs (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hTerm (i : Fin 4) : w y * ‖Dbw (a₀ : ℂ) V i (A i) x‖ ≤ spacing[y] ^ (-2 : ℤ) * K := by
    let z := x - unit _ i
    let p := centre z
    have hd : dB S y p ≤ S.L + 4 := by
      have ht := S.dF_triangle (centre x).1 x p.1
      have ht' := S.dF_triangle x z p.1
      have hc₁ : S.dF (centre x).1 x ≤ 2 := by
        rw [S.dF_comm]
        exact dF_bc_le S x
      have hc₂ : S.dF z p.1 ≤ 2 := dF_bc_le S z
      have hstep : S.dF x z ≤ S.L := (dF_unit_le S hR x i).2
      rw [hcy] at ht hc₁
      dsimp only [dB]
      linarith only [ht, ht', hc₁, hc₂, hstep]
    have hW : w y ≤ Real.exp (ρ * (S.L + 4)) * w p := by
      dsimp only [w]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ht := (S.dF_triangle y.1 p.1 base.1).trans (add_le_add hd (le_refl (S.dF p.1 base.1)))
      exact (mul_le_mul_of_nonneg_left ht hρ).trans_eq (by dsimp only [dB]; ring)
    have hShift : spacing[p] ^ (-2 : ℤ) ≤
        (S.L : ℝ)^2 * spacing[y] ^ (-2 : ℤ) * Real.exp (2 * ε * dB S y p) := by
      have h := BlockCalc.zpow_ratio_le (aB_pos S) (dB_nonneg S) hL hε (aB_up S) (aB_dn S) (-2 : ℤ) y p
      rw [show (-2 : ℤ).natAbs = 2 by norm_num, Nat.cast_ofNat] at h
      rw [mul_zpow, mul_zpow]
      exact (mul_le_mul_of_nonneg_left h (zpow_pos (a0_pos S) _).le).trans_eq (by ring)
    have hShift' : spacing[p] ^ (-2 : ℤ) ≤
        (S.L : ℝ)^2 * spacing[y] ^ (-2 : ℤ) * Real.exp (2 * ε * (S.L + 4)) :=
      hShift.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hd (by positivity)))
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (zpow_pos (hs y) _).le))
    have hBond (Z : Mat) : ‖Ad (V.val ⟨x, i, false⟩) Z‖ ≤ C * ‖Z‖ := by
      have hInside : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := by
        have h := dinf_lt_of_blk S hx
        exact_mod_cast h
      have hLen : ([⟨x, i, false⟩] : List (Bond (SequenceAverages.N0 S))).length ≤
          S.L ^ S.toDomSeq.sc y.1 := by
        simp only [List.length_singleton]
        exact pow_pos S.Lpos _
      have h := hTrans y x [⟨x, i, false⟩] (Or.inl hInside) ⟨rfl, trivial⟩ hLen Z
      simpa [Config.hol] using h
    let D := ‖Dfw (a₀ : ℂ) V i (A i) z‖
    have hD : w p * D ≤ spacing[p] ^ (-2 : ℤ) * M :=
      hForward p i z (mem_blk_bc S z)
    rw [Dbw_eq_neg_Ad_Dfw, norm_neg]
    calc
      _ ≤ w y * (C * D) := mul_le_mul_of_nonneg_left (hBond _) (Real.exp_pos _).le
      _ ≤ (Real.exp (ρ * (S.L + 4)) * w p) * (C * D) :=
        mul_le_mul_of_nonneg_right hW (mul_nonneg hC₀ (norm_nonneg _))
      _ = (C * Real.exp (ρ * (S.L + 4))) * (w p * D) := by ring
      _ ≤ (C * Real.exp (ρ * (S.L + 4))) * (spacing[p] ^ (-2 : ℤ) * M) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      _ ≤ (C * Real.exp (ρ * (S.L + 4))) *
          (((S.L : ℝ)^2 * spacing[y] ^ (-2 : ℤ) * Real.exp (2 * ε * (S.L + 4))) * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hShift' hM) (by positivity)
      _ = _ := by
        dsimp only [K]
        rw [add_mul, Real.exp_add]
        ring
  change w y * ‖∑ i, Dbw (a₀ : ℂ) V i (A i) x‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => hTerm i).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [K]
    ring)
private theorem norm_from_weighted_order {a w u M : ℝ} (ha : 0 < a) (k : ℕ)
    (h : w * a ^ k * u ≤ M) : w * u ≤ a ^ (-(k : ℤ)) * M := by
  rw [zpow_neg, zpow_natCast]
  apply (le_inv_mul_iff₀ (pow_pos ha _)).mpr
  exact (le_of_eq (by ring : a ^ k * (w * u) = w * a ^ k * u)).trans h

set_option maxHeartbeats 3600000 in
-- The concrete current sources use the same weighted scalar response as the general source estimate.
/-- The weighted scalar cutoff estimate and the local commutator bound
for the same supported current vertex. Both use the gauge function
constructed from the weighted forward gradient. -/
theorem retained_dirichlet_current_vertex_weighted_bounds {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β c C Z₀ Zβ M_A M_grad γ : ℝ}
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ)
    (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀) (hβ₁ : β ≤ 1) (y base : Bp S) (ζ : Fine → ℝ)
    (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (A J : Fin 4 → Form) (hMA : 0 ≤ M_A) (hMG : 0 ≤ M_grad) (hγ : 0 ≤ γ)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hA : ∀ i x, A i x ∈ G.lieC) (hJ : ∀ i x, J i x ∈ G.lieC)
    (hAw : ∀ (p : Bp S) i x, x ∈ block[p] →
      weight[ρ,p,base] * spacing[p] * ‖A i x‖ ≤ M_A)
    (hForward : ∀ (p : Bp S) i x, x ∈ block[p] →
      weight[ρ,p,base] * ‖Dfw (a₀ : ℂ) V i (A i) x‖ ≤ spacing[p] ^ (-2 : ℤ) * M_grad)
    (hJw : ∀ (p : Bp S) i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ) :
    let d := data[V,J,ΩD]
    let l := dirichletGaugeFunction S hG d A
    let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    let Bcut := (Z₀ + C * Zβ) * (S.L : ℝ)^2 + Z₀ * C^2 * (S.L : ℝ)^3
    let H := (S.L : ℝ) ^ (4 : ℝ) * (Bβ * (Z₀ + Zβ)) * c
    let ε_D := Real.log S.L / RM
    let M_D := 4 * C * (S.L : ℝ)^2 * Real.exp ((2 * ε_D + ρ) * (S.L + 4)) * M_grad
    let M := 24 * γ * (M_A + B * (1 + B) * M_D)
    (scalarCutoffNorm V y β ζ
      (RsD S hG d.inN d.log d.U d.aa d.ΩD (Gp[hG,V,ΩD] (currentVertexSource S d A l))) ≤
      (spacing[y] ^ (-2 : ℤ) / weight[ρ,y,base]) *
        (Real.exp (ρ * (8 * S.L + 2)) * Bcut * (B * M + B^2 * (M + M)) + H * M)
    ) ∧ ∀ (p : Bp S) i x, x ∈ block[p] →
      weight[ρ,p,base] * ‖mVert (a₀ : ℂ) V J l i x‖ ≤
        spacing[p] ^ (-3 : ℤ) * (6 * γ * (M_A + B * (1 + B) * M_D)) := by
  intro d l B Bcut H ε_D M_D M
  obtain ⟨hD, hDw⟩ := retained_dirichlet_divergence_of_forward_bounds hG V base A hρ hC hMG hTrans hV hA hForward
  have hMD : 0 ≤ M_D := by dsimp only [M_D]; positivity
  let centre (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let w (x : Fine) := weight[ρ,centre x,base]
  let Mg := B * (1 + B) * M_D
  let M' := M_A + Mg
  let f := currentVertexValueSource S d A l
  let g := currentVertexGradientSource S d A l
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum y)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hMg : 0 ≤ Mg := by dsimp only [Mg]; positivity
  have hM' : 0 ≤ M' := add_nonneg hMA hMg
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (by norm_num) hγ) hM'
  have hs (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hcentre (p : Bp S) (x : Fine) (hx : x ∈ block[p]) : centre x = p :=
    Subtype.ext (bc_of_mem_blk S.toDomSeq p.2 hx)
  have hsp (x : Fine) : vectorBlockSpacing S x = spacing[centre x] := by
    simp only [vectorBlockSpacing, aB, centre, sc_bc]
  have hGauge (x : Fine) := retained_dirichlet_gauge_weighted_pointwise hG hProp hr hρ hρr hScale hSum
    hB₀ (centre x) base x (mem_blk_bc S x) A J hMD hD hDw
  have hA' (i : Fin 4) (x : Fine) : w x * vectorBlockSpacing S x * ‖A i x‖ ≤ M' := by
    rw [hsp x]
    change weight[ρ,centre x,base] * spacing[centre x] * ‖A i x‖ ≤ M_A + Mg
    exact (hAw (centre x) i x (mem_blk_bc S x)).trans (le_add_of_nonneg_right hMg)
  have hL (x : Fine) : w x * ‖l x‖ ≤ M' :=
    (hGauge x).1.trans (le_add_of_nonneg_left hMA)
  have hDL (i : Fin 4) (x : Fine) : w x * vectorBlockSpacing S x * ‖Dfw (a₀ : ℂ) V i l x‖ ≤ M' := by
    have h := (hGauge x).2 true i
    simp only [physicalScalarDifference_apply, ite_eq_left (show (true : Bool) = true by rfl), zpow_neg_one] at h
    rw [hsp x]
    calc
      _ = spacing[centre x] * (w x * ‖Dfw (a₀ : ℂ) V i l x‖) := by ring
      _ ≤ spacing[centre x] * (spacing[centre x]⁻¹ * Mg) :=
        mul_le_mul_of_nonneg_left h (hs _).le
      _ = Mg := by rw [← mul_assoc, mul_inv_cancel₀ (hs _).ne', one_mul]
      _ ≤ M' := le_add_of_nonneg_left hMA
  have hJ' (i : Fin 4) (x : Fine) : vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ γ := by
    rw [hsp x]
    exact hJw (centre x) i x (mem_blk_bc S x)
  have hSizes (x : Fine) := currentVertex_weighted_sizes_for S d A l w (fun _ => (Real.exp_pos _).le)
    hM' hγ hA' hL hDL hJ' x
  have hfW (p : Bp S) (x : Fine) (hx : x ∈ block[p]) :
      weight[ρ,p,base] * ‖f x‖ ≤ spacing[p] ^ (-4 : ℤ) * M := by
    apply norm_from_weighted_order (hs p) 4
    have h := (hSizes x).2.1
    rw [hsp x, hcentre p x hx] at h
    simpa only [w, hcentre p x hx] using h
  have hgW (p : Bp S) (i : Fin 4) (x : Fine) (hx : x ∈ block[p]) :
      weight[ρ,p,base] * ‖g i x‖ ≤ spacing[p] ^ (-3 : ℤ) * M := by
    apply norm_from_weighted_order (hs p) 3
    have h := (hSizes x).2.2 i
    rw [hsp x, hcentre p x hx] at h
    refine (by simpa only [w, hcentre p x hx] using h :
      weight[ρ,p,base] * spacing[p]^3 * ‖g i x‖ ≤ 4 * γ * M').trans ?_
    change 4 * γ * M' ≤ 24 * γ * M'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hγ) hM'
  let Lie := GaugeGroup.lieCSubmodule hG
  have hLie (x : Fine) : l x ∈ G.lieC := scalar_green_mem hG d _ x
  have hf (x : Fine) : f x ∈ G.lieC := by
    change (∑ i, brk (Xv (a₀ : ℂ) V A l i x) (J i x)) ∈ Lie
    refine Lie.sum_mem fun i _ => GaugeGroup.commutator_mem_lieC hG ?_ (hJ i x)
    exact Lie.sub_mem (Lie.smul_mem _ (hA i x)) (Lie.smul_mem _ (scalar_Dfw_mem hG V hV l hLie i x))
  have hg (i : Fin 4) (x : Fine) : g i x ∈ G.lieC := by
    change brk (Yv (a₀ : ℂ) A l i x) (J i x) ∈ G.lieC
    exact GaugeGroup.commutator_mem_lieC hG
      (Lie.add_mem (Lie.smul_mem _ (hA i x)) (Lie.smul_mem _ (hLie x))) (hJ i x)
  refine ⟨retained_dirichlet_scalar_response_weighted_holder hG hProp hr hρ hρr hScale hSum hRM hTrans
    hC hB₀ hBβ hβ hβ₀ hβ₁ y base ζ hZ₀ hZβ hζ f g hM hM hf hg hfW hgW, ?_⟩
  intro p i x hx
  apply norm_from_weighted_order (hs p) 3
  have h := (hSizes x).1 i
  rw [hsp x, hcentre p x hx] at h
  simpa only [w, hcentre p x hx] using h

/-- The weighted cutoff Hölder estimate for the scalar part of the supported current vertex. -/
theorem retained_dirichlet_current_vertex_weighted_holder {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β c C Z₀ Zβ M_A M_grad γ : ℝ}
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ)
    (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀) (hβ₁ : β ≤ 1) (y base : Bp S) (ζ : Fine → ℝ)
    (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (A J : Fin 4 → Form) (hMA : 0 ≤ M_A) (hMG : 0 ≤ M_grad) (hγ : 0 ≤ γ)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hA : ∀ i x, A i x ∈ G.lieC) (hJ : ∀ i x, J i x ∈ G.lieC)
    (hAw : ∀ (p : Bp S) i x, x ∈ block[p] →
      weight[ρ,p,base] * spacing[p] * ‖A i x‖ ≤ M_A)
    (hForward : ∀ (p : Bp S) i x, x ∈ block[p] →
      weight[ρ,p,base] * ‖Dfw (a₀ : ℂ) V i (A i) x‖ ≤ spacing[p] ^ (-2 : ℤ) * M_grad)
    (hJw : ∀ (p : Bp S) i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ) :
    let d := data[V,J,ΩD]
    let l := dirichletGaugeFunction S hG d A
    let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    let Bcut := (Z₀ + C * Zβ) * (S.L : ℝ)^2 + Z₀ * C^2 * (S.L : ℝ)^3
    let H := (S.L : ℝ) ^ (4 : ℝ) * (Bβ * (Z₀ + Zβ)) * c
    let ε_D := Real.log S.L / RM
    let M_D := 4 * C * (S.L : ℝ)^2 * Real.exp ((2 * ε_D + ρ) * (S.L + 4)) * M_grad
    let M := 24 * γ * (M_A + B * (1 + B) * M_D)
    scalarCutoffNorm V y β ζ
      (RsD S hG d.inN d.log d.U d.aa d.ΩD (Gp[hG,V,ΩD] (currentVertexSource S d A l))) ≤
      (spacing[y] ^ (-2 : ℤ) / weight[ρ,y,base]) *
        (Real.exp (ρ * (8 * S.L + 2)) * Bcut * (B * M + B^2 * (M + M)) + H * M) :=
  (retained_dirichlet_current_vertex_weighted_bounds hG hProp hr hρ hρr hScale hSum
    hRM hTrans hC hB₀ hBβ hβ hβ₀ hβ₁ y base ζ hZ₀ hZβ hζ
    A J hMA hMG hγ hV hA hJ hAw hForward hJw).1


end

end CoreLean.WalkLocal
