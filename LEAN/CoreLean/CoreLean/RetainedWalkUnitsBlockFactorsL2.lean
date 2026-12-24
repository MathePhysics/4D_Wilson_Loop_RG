module

public import CoreLean.RetainedWalkUnitsBlockCommutatorL2
public import CoreLean.RetainedWalkUnitsBlockMixedL2
public import CoreLean.RetainedWalkUnitsBlockTransposeL2

@[expose] public section

/-! Commutator factors of the physical scalar walk in the block norms. -/
namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SequenceAverages SFBounds SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

set_option maxHeartbeats 3000000 in
/-- Apply the same output commutator bound to the value and signed
responses of the physical local inverse. -/
theorem retained_walk_unit_E_ED_blockL2 {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} {hq : (toDomains S hM hR).InD q}
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ β ε Ch B₀ Bβ Bε₀ Bεβ : ℝ} (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀) (hCh : 1 ≤ Ch)
    (hUc : ∀ i z, U i z ∈ G.complexified) (hW : WBound S (Wf S U))
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (hNearP : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch p p)
    (hLeib : RetainedWalkCubeLeibniz U q.1 (cubeC hM hR (q := q)))
    (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1)
    (hFirst : ∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ Ch / sM S q.1)
    (hVar : ∀ x ∈ block[y], ∀ z ∈ block[y], |h x - h z| ≤ (Ch / sM S q.1) * (a0 S * aB S y))
    (hSecond : ∀ z, S.ef z ∈ ΩD → ‖WalkCommutators.lapF (aC S) (fun x => (h x : ℂ)) z‖ ≤ 4 * Ch / (sM S q.1)^2)
    (g : Fine → ℝ) (hg : ∀ z, z ∉ block[y] → g z = 0)
    (f : J) (hfLie : ∀ z, f z ∈ G.lieC) (hf : ∀ z, z ∉ block[p] → f z = 0)
    (d : Bool) (ν : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ i z, z ∈ nearD T D → U i z = W i z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    let a := a0 S * aB S y
    let M := (S.L : ℝ)^S.mM
    let C := B₀ * Real.exp (-(δ * dB S y p)) * (‖g‖ * physicalScalarBlockL2 p f)
    let n := 3 * (8 * (S.L : ℝ) + 2)^4
    let Eu := Real.exp (34 * (S.L : ℝ) * δ)
    let K : Module.End ℂ J := Gp T hG (fun _ => True) logM U 1 D
    let E : Module.End ℂ J := WalksG.Kp (DeltaP S (fun _ => True) logM U 1) (hmulL h) * K * hmulL h
    physicalScalarBlockL2 y (hmulL g (E f)) ≤ ((12 + 4 * N) * Ch * S.L) * (C / M) ∧
    ((∀ z ∉ S.ef ⁻¹' ΩD, f z = 0) →
      physicalScalarBlockL2 y (hmulL g (E (signedDiff (T := S) d (aC S) U ν f))) ≤
        ((12 + 4 * N) * Ch * S.L * (1 + 2 * n * Ch * Eu)) * (C / (a * M))) := by
  intro T Ω D hUW hOps hBounds a M C n Eu K E
  let s := sM S q.1
  let aj := sp S.L S.k q.1
  let m := Ch / s
  let R := Real.exp (-(δ * dB S y p))
  let B := physicalScalarBlockL2 p f
  let P := WalksG.Kp (DeltaP S (fun _ => True) logM U 1) (hmulL h)
  let v₀ : J := K (hmulL h f)
  let v₁ : J := K (hmulL h (signedDiff (T := S) d (aC S) U ν f))
  have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S y)
  have hs : 0 < s := sM_pos (S := S) q.1
  have haj : 0 < aj := sp_pos S.Lpos _
  have hMpos : 0 < M := pow_pos (by exact_mod_cast S.Lpos : (0 : ℝ) < S.L) _
  have hCh₀ := zero_le_one.trans hCh
  have hm : 0 ≤ m := div_nonneg hCh₀ hs.le
  have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
  have hSize : a ≤ s := by
    have H : Ch / s * a ≤ Ch := hRoom
    rw [div_mul_eq_mul_div, div_le_iff₀ hs] at H
    exact le_of_mul_le_mul_left H (zero_lt_one.trans_le hCh)
  have hScale : s = M * aj := by dsimp only [s, sM, M, aj]; push_cast; rfl
  have hSpan : a ≤ (S.L : ℝ) * aj := hNear.2.2.2.1
  have hGain : m * a ≤ Ch * S.L / M := by
    refine (mul_le_mul_of_nonneg_left hSpan hm).trans_eq ?_
    dsimp only [m]
    rw [hScale]
    field_simp [hMpos.ne', haj.ne'] <;> ring
  have hB : 0 ≤ B := retained_walk_unit_blockL2_nonneg p f
  let Q := B₀ * R * B
  let P₁ := 1 + 2 * n * Ch * Eu
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg hB₀ (Real.exp_pos _).le) hB
  have hP₁ : 0 ≤ P₁ := by dsimp only [P₁, n, Eu]; positivity
  have hNormOne : ‖fun _ : Fine => (1 : ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => by simp)
  have hOne (v : J) : hmulL (fun _ : Fine => (1 : ℝ)) v = v := by
    funext z
    change ((1 : ℝ) : ℂ) • v z = v z
    simp
  have hy₃ := tcube_mono S q.1 (cubeC hM hR (q := q)) (by decide : 0 ≤ 3) hy
  have hp₃ := tcube_mono S q.1 (cubeC hM hR (q := q)) (by decide : 0 ≤ 3) hp
  let f₀ := hmulL h f
  have hf₀Lie (z : Fine) : f₀ z ∈ G.lieC := (G.lieCSubmodule hG).smul_mem _ (hfLie z)
  have hf₀ (z : Fine) (hz : z ∉ block[p]) : f₀ z = 0 := by
    change (h z : ℂ) • f z = 0
    rw [hf z hz, smul_zero]
  have hf₀L := (retained_walk_unit_blockL2_mul p h f zero_le_one (fun z _ => hh z)).trans_eq (one_mul _)
  have hBase (g' : Fine → ℝ) := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf₀L (norm_nonneg g')) (mul_nonneg hB₀ (Real.exp_pos (-(δ * dB S y p))).le)
  have hLocal (g' : Fine → ℝ) (b : Bool) (i : Fin 4) := retained_walk_unit_local_block_output_l2
    hG hM hR hme heM hGeo hδ hB₀ y p hy₃ hp₃ g' f₀ hf₀Lie hf₀ b d i ν hUW hOps hBounds
  have hDom (u : J) (z : Fine) (hz : S.ef z ∉ ΩD) : K u z = 0 := by
    let zT : Site (SequenceAverages.N0 T) := z
    let H : Site (SequenceAverages.N0 T) → Mat := fun t => piProj hG (K u t)
    have he : D.indicator H zT = K u z := congrFun (Gp_supp T hG U 1 D (fun _ => True) logM u).1 zT
    have hzD : zT ∉ D := fun h => hz h.1
    exact he.symm.trans (Set.indicator_of_notMem hzD H)
  have hLap (u : J) (z : Fine) (hz : K u z ≠ 0) :
      ‖WalkCommutators.lapF (aC S) (fun x => (h x : ℂ)) z‖ ≤ 4 * m / a := by
    have H := hSecond z (not_not.mp (fun hz' => hz (hDom u z hz')))
    refine H.trans ?_
    have hm₄ : 0 ≤ 4 * m := mul_nonneg (by norm_num) hm
    exact (show 4 * Ch / s^2 = 4 * m / s by dsimp only [m]; ring).trans_le
      (div_le_div_of_nonneg_left hm₄ ha hSize)
  have hVal₀ : physicalScalarBlockL2 y v₀ ≤ a * (a * Q) := by
    have H := (hLocal (fun _ => 1) d ν).1
    change physicalScalarBlockL2 y (hmulL (fun _ => 1) v₀) ≤ _ at H
    rw [hOne] at H
    refine H.trans ((mul_le_mul_of_nonneg_right (hBase (fun _ => 1)) (sq_nonneg a)).trans ?_)
    have H' := mul_le_mul_of_nonneg_right hNormOne (mul_nonneg (sq_nonneg a) hQ)
    exact (show B₀ * R * (‖fun _ : Fine => (1 : ℝ)‖ * B) * a^2 =
        ‖fun _ : Fine => (1 : ℝ)‖ * (a^2 * Q) by dsimp only [Q]; ring).trans_le
      (H'.trans_eq (by ring))
  have hGrad₀ (b : Bool) (i : Fin 4) :
      physicalScalarBlockL2 y (hmulL g (signedDiff (T := S) b (aC S) U i v₀)) ≤ ‖g‖ * (a * Q) :=
    (hLocal g b i).2.1.trans ((mul_le_mul_of_nonneg_right (hBase g) ha.le).trans_eq (by dsimp only [Q, R, B]; ac_rfl))
  have hCoeff : 0 ≤ 12 + 4 * (N : ℝ) := by positivity
  constructor
  · refine (retained_walk_unit_blockL2_commutator U y hW h g hg v₀ hm (mul_nonneg ha.le hQ)
      hFirst hVar (hLap (hmulL h f)) hVal₀ hGrad₀).trans ?_
    have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGain
      (mul_nonneg (norm_nonneg g) hQ)) hCoeff
    exact (show (12 + 4 * (N : ℝ)) * m * ‖g‖ * (a * Q) =
        (12 + 4 * (N : ℝ)) * ((m * a) * (‖g‖ * Q)) by ac_rfl).trans_le
      (H.trans_eq (by dsimp only [Q, C]; ring))
  · intro hfDom
    have hSource (g' : Fine → ℝ) (b : Bool) (i : Fin 4) := retained_walk_unit_cutoff_source_blockL2
      hG hM hR hme heM hGeo hδ hB₀ hCh hUc y p hy hp hNear hNearP hLeib h hh hFirst g' f hfLie hf hfDom
      b d i ν hUW hOps hBounds
    have hVal₁ : physicalScalarBlockL2 y v₁ ≤ a * (P₁ * Q) := by
      have H := (hSource (fun _ => 1) d ν).1
      change physicalScalarBlockL2 y (hmulL (fun _ => 1) v₁) ≤ _ at H
      rw [hOne] at H
      refine H.trans ?_
      have H' := mul_le_mul_of_nonneg_right hNormOne (mul_nonneg ha.le (mul_nonneg hP₁ hQ))
      exact (show P₁ * B₀ * R * (‖fun _ : Fine => (1 : ℝ)‖ * B) * a =
          ‖fun _ : Fine => (1 : ℝ)‖ * (a * (P₁ * Q)) by dsimp only [Q]; ac_rfl).trans_le
        (H'.trans_eq (one_mul _))
    have hGrad₁ (b : Bool) (i : Fin 4) :
        physicalScalarBlockL2 y (hmulL g (signedDiff (T := S) b (aC S) U i v₁)) ≤ ‖g‖ * (P₁ * Q) := by
      have hBound : physicalScalarBlockL2 y (hmulL g (signedDiff (T := S) b (aC S) U i v₁)) ≤
          P₁ * B₀ * R * (‖g‖ * B) := (hSource g b i).2
      exact hBound.trans_eq (by dsimp only [Q]; ac_rfl)
    refine (retained_walk_unit_blockL2_commutator U y hW h g hg v₁ hm (mul_nonneg hP₁ hQ)
      hFirst hVar (hLap (hmulL h (signedDiff (T := S) d (aC S) U ν f))) hVal₁ hGrad₁).trans ?_
    have hGain' : m ≤ (Ch * S.L / M) / a := (le_div_iff₀ ha).2 hGain
    have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGain'
      (mul_nonneg (norm_nonneg g) (mul_nonneg hP₁ hQ))) hCoeff
    exact (show (12 + 4 * (N : ℝ)) * m * ‖g‖ * (P₁ * Q) =
        (12 + 4 * (N : ℝ)) * (m * (‖g‖ * (P₁ * Q))) by ac_rfl).trans_le
      (H.trans_eq (by dsimp only [C, Q, P₁]; ring))

omit [NeZero N] in
/-- The common walk coefficient for the physical scalar block estimates. -/
theorem retained_walk_unit_blockL2_coefficients {nN n C_h L E : ℝ}
    (hN : 1 ≤ nN) (hn : 1 ≤ n) (hCh : 1 ≤ C_h) (hL : 1 ≤ L) (hE : 1 ≤ E) :
    let C := 2^10 * nN * n * C_h^2 * L^6 * E
    1 ≤ C ∧ 2 * C_h ≤ C ∧ 5 * C_h ≤ C ∧
    1 + 2 * n * C_h * E ≤ C ∧ (1 + C_h) * (1 + 2 * n * C_h * E) ≤ C ∧
    (12 + 4 * nN) * C_h * L ≤ C ∧
    (12 + 4 * nN) * C_h * L * (1 + 2 * n * C_h * E) ≤ C := by
  intro C
  let P := nN * n * C_h^2 * L * E
  have hN0 := zero_le_one.trans hN
  have hn0 := zero_le_one.trans hn
  have hCh0 := zero_le_one.trans hCh
  have hL0 := zero_le_one.trans hL
  have hE0 := zero_le_one.trans hE
  have hChP : C_h ≤ C_h^2 := by nlinarith only [mul_nonneg hCh0 (sub_nonneg.mpr hCh)]
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hnCh : 1 ≤ n * C_h * E :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn hCh) hE
  have hSrc : 1 + 2 * n * C_h * E ≤ 3 * n * C_h * E := by linarith only [hnCh]
  have hSrc0 : 0 ≤ 1 + 2 * n * C_h * E := by positivity
  have hA : 12 + 4 * nN ≤ 16 * nN := by linarith only [hN]
  have hM : 1 + C_h ≤ 2 * C_h := by linarith only [hCh]
  have hPC : 48 * P ≤ C := by
    calc
      _ ≤ 1024 * P := mul_le_mul_of_nonneg_right (by norm_num) hP
      _ ≤ L^5 * (1024 * P) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL)
      _ = _ := by dsimp only [P, C]; ring
  have hCₕ : C_h ≤ P := by
    calc
      _ ≤ C_h^2 := hChP
      _ ≤ (nN * n * L * E) * C_h^2 := le_mul_of_one_le_left (sq_nonneg _) <|
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN hn) hL) hE
      _ = _ := by dsimp only [P]; ring
  have hCut : 5 * C_h ≤ C := (mul_le_mul_of_nonneg_left hCₕ (by norm_num)).trans
    ((mul_le_mul_of_nonneg_right (by norm_num) hP).trans hPC)
  have hSource : n * C_h * E ≤ P := by
    calc
      _ ≤ n * C_h^2 * E := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hChP hn0) hE0
      _ ≤ (nN * L) * (n * C_h^2 * E) := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hN hL)
      _ = _ := by dsimp only [P]; ring
  have hMixed : (1 + C_h) * (1 + 2 * n * C_h * E) ≤ C := by
    refine (mul_le_mul hM hSrc hSrc0 (by positivity)).trans ?_
    have H := le_mul_of_one_le_left (by positivity : 0 ≤ 6 * n * C_h^2 * E) (one_le_mul_of_one_le_of_one_le hN hL)
    exact (show 2 * C_h * (3 * n * C_h * E) = 6 * n * C_h^2 * E by ring).trans_le
      (H.trans ((show (nN * L) * (6 * n * C_h^2 * E) = 6 * P by dsimp only [P]; ring).trans_le
        ((mul_le_mul_of_nonneg_right (by norm_num) hP).trans hPC)))
  have hComm : (12 + 4 * nN) * C_h * L * (1 + 2 * n * C_h * E) ≤ C := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hCh0) hL0) hSrc
      hSrc0 (by positivity)).trans ?_
    exact (show 16 * nN * C_h * L * (3 * n * C_h * E) = 48 * P by dsimp only [P]; ring).trans_le hPC
  have hSrc' : 1 + 2 * n * C_h * E ≤ C :=
    (hSrc.trans_eq (by ac_rfl : 3 * n * C_h * E = 3 * (n * C_h * E))).trans
      ((mul_le_mul_of_nonneg_left hSource (by norm_num : (0 : ℝ) ≤ 3)).trans
        ((mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 48) hP).trans hPC))
  exact ⟨hCh.trans (hCₕ.trans ((le_mul_of_one_le_left hP (by norm_num : (1 : ℝ) ≤ 48)).trans hPC)),
    (mul_le_mul_of_nonneg_right (by norm_num) hCh0).trans hCut, hCut, hSrc', hMixed,
    (le_mul_of_one_le_right (by positivity) (by linarith only [show 0 ≤ 2 * n * C_h * E by positivity])).trans hComm,
    hComm⟩

end

end CoreLean.WalkLocal
