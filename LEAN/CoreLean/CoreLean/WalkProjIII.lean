/-
`lem:projection-difference`(iii) of BALABAN_CORE.tex for `P_𝒟 = 𝒟P` with a left factor `𝒟` (a difference, or the
identity for `P`), on the fine model: for the sources restricted to the blocks of a set `Y` of inner points (at the
distance at least `D` from every site outside `□`, `hinner`; `lem:cube-distance`(ii) gives `D = M/(4L³)` for the points
whose block meets `□_h`),
* both points in `□`: `1_□(𝒟P - 𝒟P_□)1_Y` is the sum of the five terms (`P_diff_identity`), the fourth and the fifth
  each split in two (`T1_BB`, …, `T5b_BB`), and has the sum of their block bounds at the rate `ρ/8`;
* one point outside `□`: `1_{𝐁∖□}𝒟P1_Y` (`outP_BB`).
The block bounds of `G'`, `𝒟G'`, `C`, of the local `G'_□`, `𝒟G'_□`, `C_□`, of `𝒟(G' - G'_□)` and `G' - G'_□` on one
block, of `𝒟G'_□` on one block read in the given sequence, and the bound (ii) of `C - C_□` are the hypotheses.

* `hmul_add'`, `hmul_sub'`, `P_diff_terms`; `proj_diff_iii`.
-/
import CoreLean.WalkProjIIIT5

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma hmul_add' {n : ℕ} (ψ : Site n → ℝ) (a b : Site n → Mat) : hmul ψ (a + b) = hmul ψ a + hmul ψ b := by
  funext z; show ((ψ z : ℝ) : ℂ) • (a z + b z) = ((ψ z : ℝ) : ℂ) • a z + ((ψ z : ℝ) : ℂ) • b z; rw [smul_add]

lemma hmul_sub' {n : ℕ} (ψ : Site n → ℝ) (a b : Site n → Mat) : hmul ψ (a - b) = hmul ψ a - hmul ψ b := by
  funext z; show ((ψ z : ℝ) : ℂ) • (a z - b z) = ((ψ z : ℝ) : ℂ) • a z - ((ψ z : ℝ) : ℂ) • b z; rw [smul_sub]

lemma BB_neg_nrmB {S : SeqDom} {V : Type*} {nrm₁ : V → Bp S → ℝ} {T : V → (Site (SequenceAverages.N0 S) → Mat)}
    {Xo Xi : Finset (Bp S)} {b δ : ℝ} {p : ℤ} (h : BB (aB S) (dB S) T nrm₁ (nrmB S) Xo Xi b p δ) :
    BB (aB S) (dB S) (fun f => -T f) nrm₁ (nrmB S) Xo Xi b p δ := by
  intro f y
  rw [nrmB_neg]
  exact h f y

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

open scoped Classical in
set_option maxHeartbeats 3200000 in
include hq in
/-- **The identity of (iii) in the form of the bounds**: `1_□(𝒟Pv - 𝒟P_□v)` is the sum of the seven pieces. -/
theorem P_diff_terms [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hA : IsUnit (Acorner (S := S) hG U))
    (Dl : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) (v : Site (SequenceAverages.N0 S) → Mat) :
    hmul (blkI S (inF hM hR (q := q)))
        (Dl (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v) -
          Dl (PsD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM) v)) =
      hmul (blkI S (inF hM hR (q := q))) (Dl ((GpS hG U - GpT hM hR hq hme heM hG U)
        (Qsd S U (hmulL (inC hM hR (q := q)) (CBL hG U (hmulL (inC hM hR (q := q)) (Qd S U (GpS hG U v)))))))) +
      hmul (blkI S (inF hM hR (q := q))) (Dl (GpT hM hR hq hme heM hG U
        (Qsd S U (hmulL (inC hM hR (q := q)) ((CBL hG U - CqD hM hR hq hme heM hG U) (hmulL (inC hM hR (q := q))
          (Qd S U (GpS hG U v)))))))) +
      hmul (blkI S (inF hM hR (q := q))) (Dl (GpT hM hR hq hme heM hG U
        (Qsd S U (hmulL (inC hM hR (q := q)) (CqD hM hR hq hme heM hG U (hmulL (inC hM hR (q := q))
          (Qd S U ((GpS hG U - GpT hM hR hq hme heM hG U) v)))))))) +
      hmul (blkI S (inF hM hR (q := q))) (Dl (GpS hG U (Qsd S U
        (hmul (fun z => 1 - inC hM hR (q := q) z) (CB hG U (Qd S U (GpS hG U v))))))) +
      hmul (blkI S (inF hM hR (q := q))) (Dl (GpS hG U (Qsd S U (hmul (inC hM hR (q := q)) (CB hG U
        (hmul (fun z => 1 - inC hM hR (q := q) z) (Qd S U (GpS hG U v)))))))) -
      hmul (blkI S (inF hM hR (q := q))) (Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U
        (hmul (fun z => 1 - inC hM hR (q := q) z) (CqD hM hR hq hme heM hG U (QdT hM hR hq hme heM U
          (GpT hM hR hq hme heM hG U v))))))) -
      hmul (blkI S (inF hM hR (q := q))) (Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U
        (hmul (inC hM hR (q := q)) (CqD hM hR hq hme heM hG U (hmul (fun z => 1 - inC hM hR (q := q) z)
          (QdT hM hR hq hme heM U (GpT hM hR hq hme heM hG U v)))))))) := by
  rw [P_diff_identity hM hR hq hme heM hG U hA Dl v]
  set χ := hmulL (inC hM hR (q := q)) with hχ
  have e4 : Dl (GpS hG U (Qsd S U (((1 - χ) * CBL hG U + χ * CBL hG U * (1 - χ)) (Qd S U (GpS hG U v))))) =
      Dl (GpS hG U (Qsd S U (hmul (fun z => 1 - inC hM hR (q := q) z) (CB hG U (Qd S U (GpS hG U v)))))) +
      Dl (GpS hG U (Qsd S U (hmul (inC hM hR (q := q)) (CB hG U
        (hmul (fun z => 1 - inC hM hR (q := q) z) (Qd S U (GpS hG U v))))))) := by
    rw [LinearMap.add_apply, map_add, map_add, map_add, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
      one_sub_hmulL, one_sub_hmulL]
    rfl
  have e5 : Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U (((1 - χ) * CqD hM hR hq hme heM hG U +
        χ * CqD hM hR hq hme heM hG U * (1 - χ)) (QdT hM hR hq hme heM U (GpT hM hR hq hme heM hG U v))))) =
      Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U
        (hmul (fun z => 1 - inC hM hR (q := q) z) (CqD hM hR hq hme heM hG U (QdT hM hR hq hme heM U
          (GpT hM hR hq hme heM hG U v)))))) +
      Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U
        (hmul (inC hM hR (q := q)) (CqD hM hR hq hme heM hG U (hmul (fun z => 1 - inC hM hR (q := q) z)
          (QdT hM hR hq hme heM U (GpT hM hR hq hme heM hG U v))))))) := by
    rw [LinearMap.add_apply, map_add, map_add, map_add, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
      one_sub_hmulL, one_sub_hmulL]
    rfl
  change hmul (blkI S (inF hM hR (q := q)))
      (Dl ((GpS hG U - GpT hM hR hq hme heM hG U) (Qsd S U (χ (CBL hG U (χ (Qd S U (GpS hG U v))))))) +
        Dl (GpT hM hR hq hme heM hG U (Qsd S U (χ ((CBL hG U - CqD hM hR hq hme heM hG U)
          (χ (Qd S U (GpS hG U v))))))) +
        Dl (GpT hM hR hq hme heM hG U (Qsd S U (χ (CqD hM hR hq hme heM hG U
          (χ (Qd S U ((GpS hG U - GpT hM hR hq hme heM hG U) v))))))) +
        Dl (GpS hG U (Qsd S U (((1 - χ) * CBL hG U + χ * CBL hG U * (1 - χ)) (Qd S U (GpS hG U v))))) -
        Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U (((1 - χ) * CqD hM hR hq hme heM hG U +
          χ * CqD hM hR hq hme heM hG U * (1 - χ)) (QdT hM hR hq hme heM U (GpT hM hR hq hme heM hG U v)))))) = _
  rw [e4, e5]
  simp only [hmul_add', hmul_sub']
  abel

open scoped Classical in
set_option maxHeartbeats 6400000 in
include hq in
/-- **`lem:projection-difference`(iii) for `𝒟P`**: with the sources restricted to the blocks of the inner points `Y`,
`1_□(𝒟P - 𝒟P_□)1_Y` has the block bound `(B₁ + ⋯ + B₅ᵦ, p₀ - 2, ρ/8)` from `Y` to `□`, and `1_{𝐁∖□}𝒟P1_Y` the block
bound `(B_out, p₀ - 2, ρ/8)` from `Y` to the points outside `□`; the gains `e^{-(ρ/4)D}`, `e^{-(ρ/2)D}`, `e^{-(ρ/8)D}`
are in the constants of the fourth and fifth terms and of the second statement, the constants of the first three terms
carry those of their hypotheses (`hD1`, `hCd`, `hD2`). -/
theorem proj_diff_iii [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hA : IsUnit (Acorner (S := S) hG U))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWST : ∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq (((cubeT hM hR hq hme heM).toDomSeq).sc y) y, ∀ Z : Mat,
        ‖Ad (Wf (cubeT hM hR hq hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧
          ‖Ad (Wf (cubeT hM hR hq hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin : Finset (Bp S)) (hY : NearPts hM hR (q := q) Yin) (Dl : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {bG bC bD K1 κ1 Bd δd KT κT K2 κ2 Kc θ bGT bDT ρ c cT D : ℝ} {p0 : ℤ}
    (hbG : 0 ≤ bG) (hbC : 0 ≤ bC) (hbD : 0 ≤ bD) (hK1 : 0 ≤ K1) (hBd : 0 ≤ Bd) (hKT : 0 ≤ KT) (hK2 : 0 ≤ K2)
    (hKc : 0 ≤ Kc) (hbGT : 0 ≤ bGT) (hbDT : 0 ≤ bDT) (hρ : 0 ≤ ρ)
    (hκ1 : ρ / 2 ≤ κ1) (hρd : ρ ≤ δd) (hκT : ρ / 2 ≤ κT) (hκ2 : ρ ≤ κ2) (hθ : ρ ≤ θ)
    (hGp : BB (aB S) (dB S) (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ) (nrmB S) (nrmB S)
      Finset.univ Finset.univ bG 2 ρ)
    (hC : BB (aB S) (dB S) (CB hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ)
    (hDG : BB (aB S) (dB S) (fun g => Dl (GpS hG U g)) (nrmB S) (nrmB S) Finset.univ Finset.univ bD p0 ρ)
    (hD1 : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ inF hM hR (q := q) → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ inF hM hR (q := q), nrmB S ((Dl * (GpS hG U - GpT hM hR hq hme heM hG U)) g) y ≤
        K1 * aB S y ^ p0 * Real.exp (-(κ1 * dB S y y'')) * gs)
    (hCd : ∀ ν : Site (SequenceAverages.N0 S) → Mat, EB hG ν = ν → hmul (inC hM hR (q := q)) ν = ν →
      ∀ y ∈ inF hM hR (q := q), ‖CB hG U ν y.1 - CqD hM hR hq hme heM hG U ν y.1‖ ≤
        Bd * aB S y ^ (-4 : ℤ) * ∑ y' ∈ inF hM hR (q := q), Real.exp (-(δd * dB S y y')) * nrmD S ν y')
    (hDT : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ inF hM hR (q := q) → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ inF hM hR (q := q), nrmB S ((Dl * GpT hM hR hq hme heM hG U) g) y ≤
        KT * aB S y ^ p0 * Real.exp (-(κT * dB S y y'')) * gs)
    (hD2 : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ Yin → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ inF hM hR (q := q), nrmB S ((GpS hG U - GpT hM hR hq hme heM hG U) g) y ≤
        K2 * aB S y ^ (2 : ℤ) * Real.exp (-(κ2 * dB S y y'')) * gs)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hGT : BB (aB TT) (dB TT) (GpT hM hR hq hme heM hG U) (nrmB TT) (nrmB TT) Finset.univ Finset.univ bGT 2 ρ)
    (hDGT : BB (aB TT) (dB TT) (fun g => Dl (GpT hM hR hq hme heM hG U g)) (nrmB TT) (nrmB TT) Finset.univ
      Finset.univ bDT p0 ρ)
    (hinner : ∀ y' ∈ Yin, ∀ z : Site (SequenceAverages.N0 S), inC hM hR (q := q) z = 0 → D ≤ S.dF z y'.1)
    (hε : 32 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hεT : 32 * (Real.log (cubeT hM hR hq hme heM).L / (((cubeT hM hR hq hme heM).R *
      (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 16 * dB S y z)) ≤ c)
    (hsumT : ∀ y : Bp (cubeT hM hR hq hme heM), ∑ z : Bp (cubeT hM hR hq hme heM),
      Real.exp (-(ρ / 16 * dB (cubeT hM hR hq hme heM) y z)) ≤ cT) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S (inF hM hR (q := q)))
        (Dl (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ (hmul (blkI S Yin) f)) -
          Dl (PsD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM)
            (hmul (blkI S Yin) f))))
      (nrmB S) (nrmB S) (inF hM hR (q := q)) Yin
      (c * (S.L : ℝ) ^ 2 * (2 * K1 * (c * (S.L : ℝ) ^ 2 * (bC * (2 * bG)))) +
        c * (S.L : ℝ) ^ 2 * (2 * KT * (c * (S.L : ℝ) ^ 2 * (Bd * Real.sqrt N * (2 * bG)))) +
        c * (S.L : ℝ) ^ 2 * (2 * KT * (c * (S.L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * K2)))) +
        c * (S.L : ℝ) ^ 2 * (bD * 2 * (c * (S.L : ℝ) ^ 2 * (bC * (2 * bG)) * Real.exp (-(ρ / 2 / 2 * D)))) +
        c * (S.L : ℝ) ^ 2 * (bD * 2 * (c * (S.L : ℝ) ^ 2 * (bC * (2 * bG * Real.exp (-(ρ / 2 * D)))))) +
        cT * ((TT).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((TT).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT)) *
          Real.exp (-(ρ / 2 / 2 * D)))) +
        cT * ((TT).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((TT).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT *
          Real.exp (-(ρ / 2 * D)))))))
      (p0 + (-4 + 2)) (ρ / 8) ∧
    BB (aB S) (dB S)
      (fun f => hmul (blkI S (outF hM hR (q := q)))
        (Dl (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ (hmul (blkI S Yin) f))))
      (nrmB S) (nrmB S) (outF hM hR (q := q)) Yin
      (c * (S.L : ℝ) ^ 2 * (bD * (c * (S.L : ℝ) ^ 2 * (2 * bC * 2 * bG))) * Real.exp (-(ρ / 4 / 2 * D)))
      (p0 + (-4 + 2)) (ρ / 8) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnB : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmB S v y := fun v y => nrmB_nonneg v y
  have hd : ∀ y z : Bp S, 0 ≤ dB S y z := fun y z => dB_nonneg _ y z
  have hsum8 : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ c := fun y =>
    (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsum y)
  have hε16 : 16 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ := by linarith
  have hc : 0 ≤ c := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  have hcT : 0 ≤ cT := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB (TT) 0⟩⟩ : Nonempty (Bp (TT)))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumT ⟨y0, hy0⟩)
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hba : ∀ {b : ℝ}, 0 ≤ b → ∀ y ∈ inF hM hR (q := q), 0 ≤ b * aB S y ^ (p0 + (-4 + 2)) :=
    fun hb y _ => mul_nonneg hb (zpow_pos (aB_pos S y) _).le
  -- the seven pieces at the rate `ρ/8`
  have h1 := BB_rate_mono hd hnB (hba (by positivity)) (by linarith : ρ / 8 ≤ ρ / 4)
    (T1_BB hM hR hq hme heM hG U hWS Yin Dl hbG hbC hK1 hρ hκ1 hGp hC hD1 hε16 hsum8)
  have h2 := BB_rate_mono hd hnB (hba (by positivity)) (by linarith : ρ / 8 ≤ ρ / 4)
    (T2_BB hM hR hq hme heM hG U hWS Yin Dl hbG hBd hKT hρ hρd hκT hGp hCd hDT hε16 hsum8)
  have h3 := BB_rate_mono hd hnB (hba (by positivity)) (by linarith : ρ / 8 ≤ ρ / 4)
    (T3_BB hM hR hq hme heM hG U hWS Yin Dl hK2 hKc hKT hρ hκ2 hθ hκT hD2 hloc hDT hε16 hsum8)
  have h4a := BB_rate_mono hd hnB (hba (by positivity)) (by linarith : ρ / 8 ≤ ρ / 2 / 2 / 2)
    (T4a_BB hM hR hG U hWS Yin Dl hbG hbC hbD hρ hGp hC hDG hinner hε hsum)
  have h4b := BB_rate_mono hd hnB (hba (by positivity)) (by linarith : ρ / 8 ≤ ρ / 2 / 2 / 2)
    (T4b_BB hM hR hG U hWS Yin Dl hbG hbC hbD hρ hGp hC hDG hinner hε hsum)
  have h5a := BB_rate_mono hd hnB (hba (by positivity)) (by linarith : ρ / 8 ≤ ρ / 2 / 2 / 2)
    (T5a_BB hM hR hq hme heM hG U hWST Yin hY Dl hbGT hKc hbDT hρ hθ hGT hDGT hloc hinner hεT hsumT)
  have h5b := BB_rate_mono hd hnB (hba (by positivity)) (by linarith : ρ / 8 ≤ ρ / 2 / 2 / 2)
    (T5b_BB hM hR hq hme heM hG U hWST Yin hY Dl hbGT hKc hbDT hρ hθ hGT hDGT hloc hinner hεT hsumT)
  -- the sum
  have hsub : ∀ (u v : Site (SequenceAverages.N0 S) → Mat) y, nrmB S (u + v) y ≤ nrmB S u y + nrmB S v y :=
    fun u v y => nrmB_add_le u v y
  have hsum7 := BB_add hsub hnB (BB_add hsub hnB (BB_add hsub hnB (BB_add hsub hnB (BB_add hsub hnB
    (BB_add hsub hnB h1 h2) h3) h4a) h4b) (BB_neg_nrmB h5a)) (BB_neg_nrmB h5b)
  refine ⟨BB_congr (fun f => ?_) hsum7, ?_⟩
  · refine Eq.trans ?_ (P_diff_terms hM hR hq hme heM hG U hA Dl _).symm
    simp only [sub_eq_add_neg]
  · exact BB_rate_mono hd hnB (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le)
      (by linarith : ρ / 8 ≤ ρ / 4 / 2)
      (outP_BB hM hR hG U hA hWS Yin Dl hbG hbC hbD hρ hGp hC hDG hinner hε16 hsum8)

end WalkLocal
end CoreLean

end
