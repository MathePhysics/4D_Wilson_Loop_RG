module

public import CoreLean.RetainedWalkUnitsMixed
public import CoreLean.RetainedWalkUnitsCommutator
public import CoreLean.RetainedWalkUnitsMixedFactor

@[expose] public section

/-! Output commutator estimates for the scalar mixed walk factor. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SmallFieldDecay SequenceAverages SFBounds SequenceOperators PairConcrete Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxHeartbeats 2500000 in
-- Use the signed stencil and the constraint row at the same physical output site.
/-- The scalar output commutator bound used in the mixed walk-factor estimate. -/
theorem retained_walk_unit_commutator_output_bound (U : Cfg) (h : Fine → ℝ) (v : J)
    (y : Bp S) (x : Fine) (hx : x ∈ block[y])
    (hW : ∀ z ∈ block[y], ∀ X : Mat,
      ‖Ad (Wf S U y.1 z) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (Wf S U y.1 z)⁻¹ X‖ ≤ 2 * ‖X‖)
    {m F D : ℝ} (hm : 0 ≤ m) (hF : 0 ≤ F) (hD : 0 ≤ D)
    (hValue : ∀ z ∈ block[y], ‖v z‖ ≤ F)
    (hGrad : ∀ b i, ‖signedDiff (T := S) b (aC S) U i v x‖ ≤ D)
    (hCutVar : ∀ z ∈ block[y], |h x - h z| ≤ m * (a0 S * aB S y))
    (hFirst : ∀ b i, ‖walkCubeCutoffDifference b i h x‖ ≤ m)
    (hSecond : v x ≠ 0 →
      ‖WalkCommutators.lapF (aC S) (fun z => (h z : ℂ)) x‖ ≤ 4 * m / (a0 S * aB S y)) :
    ‖(WalksG.Kp (DeltaP S (fun _ => True) logM U 1) (hmulL h)) v x‖ ≤
      20 * m * (D + F / (a0 S * aB S y)) := by
  let a := a0 S * aB S y
  have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S y)
  let hC : Fine → ℂ := fun z => h z
  let d (b : Bool) (i : Fin 4) := walkCubeCutoffDifference b i h x
  let w (b : Bool) (i : Fin 4) := signedDiff (T := S) b (aC S) U i v x
  let Y := ∑ i : Fin 4, (d true i • w true i + d false i • w false i)
  let Z := WalkCommutators.lapF (aC S) hC x • v x
  have he : (h x : ℂ) • Lap (aC S) U v x - Lap (aC S) U (hmulL h v) x = Y - Z :=
    WalkCommutators.comm_lap_scalar (aC S) U hC v x
  have hN := retained_walk_unit_constraint_at_block U h y hW x hx v hm hF hValue hCutVar
  have hTerm (b : Bool) (i : Fin 4) : ‖d b i • w b i‖ ≤ m * D := by
    rw [norm_smul]
    exact mul_le_mul (hFirst b i) (hGrad b i) (norm_nonneg _) hm
  have hY : ‖Y‖ ≤ 8 * m * D := by
    calc
      _ ≤ ∑ i : Fin 4, ‖d true i • w true i + d false i • w false i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 4, (m * D + m * D) := Finset.sum_le_sum fun i _ =>
        (norm_add_le _ _).trans (add_le_add (hTerm true i) (hTerm false i))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]; ring
  have hZ : ‖Z‖ ≤ (4 * m / a) * F := by
    by_cases h0 : v x = 0
    · simp only [Z, h0, smul_zero, norm_zero]
      positivity
    · dsimp only [Z]
      rw [norm_smul]
      exact mul_le_mul (hSecond h0) (hValue x hx) (norm_nonneg _) (by positivity)
  rw [retained_walk_unit_scalar_commutator_at U h v x, he]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hY hZ)) hN)).trans ?_
  change 8 * m * D + 4 * m / a * F + 4 * m / a * F ≤ 20 * m * (D + F / a)
  have hFx : 0 ≤ m * (F / a) := mul_nonneg hm (div_nonneg hF ha.le)
  simp only [div_eq_mul_inv] at hFx ⊢
  linarith only [mul_nonneg hm hD, hFx]

set_option maxHeartbeats 2600000 in
-- Both physical output operators are estimated from the same response profiles.
/-- The two pointwise mixed-factor estimates of clause (iii), with the
common manuscript coefficient. -/
theorem retained_walk_units_mixed_output_pointwise (U : Cfg)
    {j : ℕ} {c : Tor (ellT S.L S.mT)} {δ Ch : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hLeibniz : RetainedWalkCubeLeibniz U j c)
    (y p : Bp S) (x : Fine) (hx : x ∈ block[y])
    (hNear : RetainedWalkCubeNeighbourhood j c δ Ch y p)
    (hW : ∀ z ∈ block[y], ∀ X : Mat,
      ‖Ad (Wf S U y.1 z) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (Wf S U y.1 z)⁻¹ X‖ ≤ 2 * ‖X‖)
    (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1)
    (hFirst : ∀ b i, ‖walkCubeCutoffDifference b i h x‖ ≤ Ch / sM S j)
    (hVar : ∀ z ∈ block[y], |h x - h z| ≤ (Ch / sM S j) * (a0 S * aB S y))
    (v : J)
    (hSecond : v x ≠ 0 →
      ‖WalkCommutators.lapF (aC S) (fun z => (h z : ℂ)) x‖ ≤ 4 * Ch / (sM S j)^2)
    {B₀ B' A H : ℝ} (hB₀ : 0 ≤ B₀) (hBB : B₀ ≤ B') (hA : 0 ≤ A) (hAH : A ≤ H)
    (b : Bool) (i : Fin 4) :
    let a := a0 S * aB S y
    let R := Real.exp (-(δ * dB S y p))
    let E := Real.exp (34 * (S.L : ℝ) * δ)
    let n := 3 * (8 * (S.L : ℝ) + 2)^4
    let Cn := 2^10 * (N : ℝ) * n * Ch^2 * (S.L : ℝ)^6 * E
    (∀ z ∈ block[y], ‖v z‖ ≤ 3 * n * Ch * (S.L : ℝ)^2 * B₀ * a * E * (R * A)) →
    (∀ d i, ‖signedDiff (T := S) d (aC S) U i v x‖ ≤ 8 * n * Ch * S.L * B' * E * (R * H)) →
    ‖signedDiff (T := S) b (aC S) U i (hmulL h v) x‖ ≤ Cn * B' * (R * H) ∧
    a * (S.L : ℝ)^S.mM * ‖(WalksG.Kp (DeltaP S (fun _ => True) logM U 1) (hmulL h)) v x‖ ≤
      Cn * B' * (R * H) := by
  intro a R E n Cn hVal hGrad
  let m := Ch / sM S j
  let M : ℝ := (S.L : ℝ)^S.mM
  let aj := sp S.L S.k j
  have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S y)
  have haj : 0 < aj := Lattices.sp_pos S.Lpos _
  have hCh₀ : 0 ≤ Ch := zero_le_one.trans hCh
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hM : 0 < M := pow_pos (zero_lt_one.trans_le hL) _
  have hsM : sM S j = M * aj := by dsimp only [sM, M, aj]; push_cast; rfl
  have hsMpos := sM_pos (S := S) j
  have hm : 0 ≤ m := div_nonneg hCh₀ hsMpos.le
  have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
  have haScale : a ≤ S.L * aj := hNear.2.2.2.1
  have haM : a ≤ sM S j := by
    have h' := hRoom
    dsimp only [m] at h'
    rw [div_mul_eq_mul_div, div_le_iff₀ hsMpos] at h'
    exact le_of_mul_le_mul_left h' (zero_lt_one.trans_le hCh)
  have hma : m * a * M ≤ Ch * S.L := by
    calc
      _ ≤ m * (S.L * aj) * M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haScale hm) hM.le
      _ = _ := by dsimp only [m]; rw [hsM]; field_simp [haj.ne', hM.ne']
  have hE : 1 ≤ E := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
  have hn : 1 ≤ n := by
    dsimp only [n]
    have h' := one_le_pow₀ (show 1 ≤ 8 * (S.L : ℝ) + 2 by linarith) (n := 4)
    linarith
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hR₀ : 0 ≤ R := (Real.exp_pos _).le
  have hH : 0 ≤ H := hA.trans hAH
  have hB : 0 ≤ B' := hB₀.trans hBB
  let F₀ := 3 * n * Ch * (S.L : ℝ)^2 * B₀ * a * E * (R * A)
  let F₁ := 8 * n * Ch * S.L * B' * E * (R * H)
  have hF₀ : 0 ≤ F₀ := by dsimp only [F₀]; positivity
  have hF₁ : 0 ≤ F₁ := by dsimp only [F₁]; positivity
  have hV (z : Fine) (hz : z ∈ block[y]) : ‖v z‖ ≤ F₀ := hVal z hz
  have hY : ‖signedDiff (T := S) b (aC S) U i (hmulL h v) x‖ ≤
      |h (walkCubeShift b i x)| * ‖signedDiff (T := S) b (aC S) U i v x‖ +
        ‖walkCubeCutoffDifference b i h x‖ * ‖v x‖ := by
    rw [(hLeibniz b i x h v).1]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · let D := ‖walkCubeCutoffDifference b i h x‖
    have hDabs : |D| = D := abs_of_nonneg (norm_nonneg _)
    have hGrad' : ‖signedDiff (T := S) b (aC S) U i v x‖ ≤ 8 * n * Ch * S.L * E * B' * R * H :=
      (hGrad b i).trans_eq (by ring)
    have hVal' : ‖v x‖ ≤ 3 * n * Ch * (S.L : ℝ)^2 * E * B₀ * a * R * A :=
      (hVal x hx).trans_eq (by ring)
    have hRaw := vec_units_iii (zero_le_one.trans hn) hCh₀ (Nat.cast_nonneg S.L)
      (zero_le_one.trans hE) hB₀ hBB ha.le hR₀ hA hAH hRoom (hh _)
      (hDabs.trans_le (hFirst b i)) hGrad' hVal' (norm_nonneg _) (norm_nonneg _)
      (by simpa only [hDabs] using hY)
    have hC := (consts_le_Cn hN hn hCh hL (show (1 : ℝ) ≤ 1 from le_rfl)).2.2.2.2.2.1
    have hCoef := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ E * B' * (R * H))
    exact hRaw.trans (by dsimp only [Cn]; nlinarith only [hCoef])
  · have hSec (hz : v x ≠ 0) : ‖WalkCommutators.lapF (aC S) (fun z => (h z : ℂ)) x‖ ≤ 4 * m / a := by
      refine (hSecond hz).trans ?_
      have h' : a / sM S j ≤ 1 := (div_le_one hsMpos).mpr haM
      have h'' := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 4 * Ch / (sM S j * a))
      calc
        _ = (4 * Ch / (sM S j * a)) * (a / sM S j) := by field_simp [ha.ne', hsMpos.ne']
        _ ≤ (4 * Ch / (sM S j * a)) * 1 := h''
        _ = _ := by dsimp only [m]; ring
    have hComm := retained_walk_unit_commutator_output_bound U h v y x hx hW hm hF₀ hF₁
      hV hGrad hVar hFirst hSec
    have hL₂ : (S.L : ℝ) ≤ (S.L : ℝ)^2 := by nlinarith only [hL, sq_nonneg ((S.L : ℝ) - 1)]
    have hF₀a : F₀ / a ≤ 3 * n * Ch * (S.L : ℝ)^2 * E * B' * (R * H) := by
      calc
        _ = (3 * n * Ch * (S.L : ℝ)^2 * E) * (B₀ * (R * A)) := by dsimp only [F₀]; field_simp [ha.ne']
        _ ≤ (3 * n * Ch * (S.L : ℝ)^2 * E) * (B' * (R * H)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hBB (mul_le_mul_of_nonneg_left hAH hR₀)
            (by positivity) hB) (by positivity)
        _ = _ := by ring
    have hF₁a : F₁ ≤ 8 * n * Ch * (S.L : ℝ)^2 * E * B' * (R * H) := by
      calc
        _ = (S.L : ℝ) * (8 * n * Ch * E * B' * (R * H)) := by dsimp only [F₁]; ring
        _ ≤ (S.L : ℝ)^2 * (8 * n * Ch * E * B' * (R * H)) :=
          mul_le_mul_of_nonneg_right hL₂ (by positivity)
        _ = _ := by ring
    have hSum := add_le_add hF₁a hF₀a
    have hNorm := mul_le_mul_of_nonneg_left hComm (by positivity : 0 ≤ a * M)
    have h11 : 0 ≤ 220 * n * Ch * (S.L : ℝ)^2 * E * B' * (R * H) := by positivity
    have hResult :
        a * M * ‖(WalksG.Kp (DeltaP S (fun _ => True) logM U 1) (hmulL h)) v x‖ ≤
          220 * n * Ch^2 * (S.L : ℝ)^3 * E * B' * (R * H) := by
      refine hNorm.trans ?_
      calc
        _ = (20 * (m * a * M)) * (F₁ + F₀ / a) := by ring
        _ ≤ (20 * (m * a * M)) * (11 * n * Ch * (S.L : ℝ)^2 * E * B' * (R * H)) :=
          mul_le_mul_of_nonneg_left (hSum.trans_eq (by ring)) (by positivity)
        _ = (m * a * M) * (220 * n * Ch * (S.L : ℝ)^2 * E * B' * (R * H)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hma h11).trans_eq (by ring)
    have hL₃ : 1 ≤ (S.L : ℝ)^3 := one_le_pow₀ hL
    have hNL := one_le_mul_of_one_le_of_one_le hN hL₃
    have hLower := mul_le_mul_of_nonneg_right hNL (by positivity : 0 ≤ 220 * n * Ch^2 * (S.L : ℝ)^3 * E)
    have hCoef : 220 * n * Ch^2 * (S.L : ℝ)^3 * E ≤ Cn := by
      dsimp only [Cn]
      nlinarith only [hLower, mul_nonneg (Nat.cast_nonneg N)
        (show 0 ≤ n * Ch^2 * (S.L : ℝ)^6 * E by positivity)]
    exact hResult.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef hB)
      (mul_nonneg hR₀ hH))

set_option maxHeartbeats 2400000 in
-- Read all derivatives from the same signed-source response of the local physical inverse.
/-- The pointwise part of clause (iii) at the retained local scalar inverse. -/
theorem retained_walk_units_mixed_pointwise_local {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ Ch β ε B₀ Bzero Bβ Bε₀ Bεβ : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hB₀ : 0 ≤ B₀) (hBzero : 0 ≤ Bzero) (hBε₀ : 0 ≤ Bε₀)
    (hLeibniz : RetainedWalkCubeLeibniz U q.1 (cubeC hM hR (q := q)))
    (hUc : ∀ i z, U i z ∈ G.complexified)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (hNearP : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch p p)
    (hW : ∀ z ∈ block[y], ∀ X : Mat,
      ‖Ad (Wf S U y.1 z) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (Wf S U y.1 z)⁻¹ X‖ ≤ 2 * ‖X‖)
    (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1) (hProducts : RetainedWalkCubeProducts U V q.1 h Ch y p)
    (hFirst : ∀ b i z, ‖walkCubeCutoffDifference b i h z‖ ≤ Ch / sM S q.1)
    (x : Fine) (hx : x ∈ block[y])
    (hVar : ∀ z ∈ block[y], |h x - h z| ≤ (Ch / sM S q.1) * (a0 S * aB S y))
    (hSecond : S.ef x ∈ ΩD →
      ‖WalkCommutators.lapF (aC S) (fun z => (h z : ℂ)) x‖ ≤ 4 * Ch / (sM S q.1)^2)
    (f : J) (hfLie : ∀ z, f z ∈ G.lieC) (hf : ∀ z ∉ walkCubeEnlargedBlock p, f z = 0)
    (hfDom : ∀ z ∉ S.ef ⁻¹' ΩD, f z = 0) (b d : Bool) (i κ : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ κ z, z ∈ nearD T D → U κ z = W κ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    let v := Gp T hG (fun _ => True) logM U 1 D (hmulL h (signedDiff (T := S) d (aC S) U i f))
    let a := a0 S * aB S y
    let R := Real.exp (-(δ * dB S y p))
    let E := Real.exp (34 * (S.L : ℝ) * δ)
    let Cn := 2^10 * (N : ℝ) * (3 * (8 * (S.L : ℝ) + 2)^4) * Ch^2 * (S.L : ℝ)^6 * E
    let C := Cn * (B₀ + Bzero + Bε₀ + Bε₀) * (R * walkUnitHolder U p ε f)
    ‖signedDiff (T := S) b (aC S) U κ (hmulL h v) x‖ ≤ C ∧
    a * (S.L : ℝ)^S.mM * ‖(WalksG.Kp (DeltaP S (fun _ => True) logM U 1) (hmulL h)) v x‖ ≤ C := by
  intro T Ω D hUW hOps hBounds v a R E Cn C
  have hProfile := retained_walk_unit_mixed_response_bounds hG hM hR hme heM hq hGeo hδ hCh hε hε₁
    hB₀ hBε₀ hLeibniz hUc y p hy hp hNear hNearP h hh hProducts hFirst f hfLie hf hfDom d i hUW hOps hBounds
  have hDist (z : Fine) (hz : z ∈ block[y]) : Blocks.dinf z y.1 ≤ 4 * S.L ^ S.toDomSeq.sc y.1 := by
    have h := dinf_le_half S hz
    have H := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc y.1)
    omega
  have hvDom (hz : v x ≠ 0) : S.ef x ∈ ΩD := by
    by_contra hx'
    let xT : Site (SequenceAverages.N0 T) := x
    have hxD : xT ∉ D := fun hd => hx' hd.1
    have hvFix : piF0 hG D v = v :=
      (Gp_supp T hG U 1 D (fun _ => True) logM (hmulL h (signedDiff (T := S) d (aC S) U i f))).1
    let P : Site (SequenceAverages.N0 T) → Mat := fun t => piProj hG (v t)
    have hvx : D.indicator P xT = v x := congrFun hvFix xT
    exact hz (hvx.symm.trans (Set.indicator_of_notMem hxD P))
  have hAbs : ‖f‖ ≤ walkUnitHolder U p ε f := le_add_of_nonneg_left holderNorm_nonneg
  have hOutput := retained_walk_units_mixed_output_pointwise U hδ hCh hLeibniz y p x hx hNear hW
    h hh (fun b i => hFirst b i x) hVar v (fun hz => hSecond (hvDom hz))
    hB₀ (le_add_of_nonneg_right hBε₀) (norm_nonneg f) hAbs b κ
    (fun z hz => (hProfile z (hDist z hz)).1.trans_eq (by ring))
    (fun b i => ((hProfile x (hDist x hx)).2 b i).trans_eq (by ring))
  have hBig : B₀ + Bε₀ ≤ B₀ + Bzero + Bε₀ + Bε₀ := by linarith only [hBzero, hBε₀]
  have hC : 0 ≤ Cn := by dsimp only [Cn, E]; positivity
  have hH : 0 ≤ walkUnitHolder U p ε f := (norm_nonneg f).trans hAbs
  have hCoeff : Cn * (B₀ + Bε₀) * (R * walkUnitHolder U p ε f) ≤ C :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBig hC)
      (mul_nonneg (Real.exp_pos (-(δ * dB S y p))).le hH)
  exact ⟨hOutput.1.trans hCoeff, hOutput.2.trans hCoeff⟩

end

end CoreLean.WalkLocal
