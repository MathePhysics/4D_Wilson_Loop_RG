module

public import CoreLean.GU4

@[expose] public section

/-! # `lem:g-walks`: the block bound of `ρ₁ = χ₁X_□(1 − χ₁)C_□χ` for an operator `X_□` with a block bound

BALABAN_CORE.tex, proof of `lem:projection-difference`(ii) and of `lem:g-walks`, "terms of one cube" (l. 9968): the
argument of `rho1_BB` uses of `X_□` only its block bound `(b_X, 4, ρ_□)` in the local sequence. `rho1X_BB` is that
argument for an arbitrary operator `X` with this block bound; in the identity of `R_G` the operator is the block kernel
of the local sequence formed on the retained data, `blockSiteOp` (with the corners of the local Dirichlet domain).
* `rho1X_BB`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

open scoped Classical in
include hq in
/-- **The block bound of `ν ↦ χ₁X(1 − χ₁)C_□ψ`** from `□` to `□̃¹` for an operator `X` with the block bound
`(b_X, 4, ρ_□)` in the local sequence: the gain `e^{-(δ/2)M/L³}` of `(1 − χ₁)C_□ψ` there, `lem:composition`, and the
passage to the given data. -/
theorem rho1X_BB {Ωq : Set (Site (SequenceAverages.N0 S))} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (X : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {Kc θ bXq ρq δ cT : ℝ} (hKc : 0 ≤ Kc) (hbXq : 0 ≤ bXq) (hδ : 0 ≤ δ) (hδθ : δ ≤ θ) (hδq : δ / 2 ≤ ρq)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          Ωq (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hXq : BB (aB (cubeT hM hR hq hme heM)) (dB (cubeT hM hR hq hme heM)) (X)
      (nrmD (cubeT hM hR hq hme heM)) (nrmD (cubeT hM hR hq hme heM)) Finset.univ Finset.univ bXq (2 + 2) ρq)
    (hεT : 4 * (Real.log (cubeT hM hR hq hme heM).L / (((cubeT hM hR hq hme heM).R *
      (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ)) ≤ δ / 8)
    (hsumT : ∀ y : Bp (cubeT hM hR hq hme heM), ∑ z : Bp (cubeT hM hR hq hme heM),
      Real.exp (-(δ / 8 * dB (cubeT hM hR hq hme heM) y z)) ≤ cT) :
    BB (aB S) (dB S)
      (fun f => hmul (chiC hM hR (q := q)) (X (hmul (fun z => 1 - chiC hM hR (q := q) z)
        (CqX hM hR hq hme heM Ωq hG U (hmul (inC hM hR (q := q)) f)))))
      (nrmD S) (nrmD S) (chF hM hR (q := q)) (inF hM hR (q := q))
      (cT * (S.L : ℝ) ^ 4 * (bXq * (Real.sqrt N * Kc * Real.exp (-(δ / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))))))
      0 (δ / 4) := by
  have hL1 : (1 : ℝ) ≤ (TT).L := by exact_mod_cast (TT).Lpos
  have hε0 : 0 ≤ Real.log (TT).L / (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnT : ∀ (v : Site (SequenceAverages.N0 (TT)) → Mat) y, 0 ≤ nrmD TT v y := fun v y => nrmD_nonneg _ v y
  have hb : 0 ≤ Real.sqrt N * Kc := mul_nonneg (Real.sqrt_nonneg _) hKc
  have hcT : 0 ≤ cT := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB (TT) 0⟩⟩ : Nonempty (Bp (TT)))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumT ⟨y0, hy0⟩)
  -- `(1 - χ₁)C_□ψ` in the local sequence, with the gain
  have hT := BB_rate_mono (fun y z => dB_nonneg _ y z) hnT (fun y _ => by
    have := aB_pos (TT) y; positivity) hδθ (Cq_kernel_T hM hR hq hme heM hG U hKc hloc)
  have hA := BB_pre_hmul TT (ψ := inC (S := S) hM hR (q := q)) (inC_abs (S := S) hM hR) hb hT
  have hB := BB_hmul_out TT (φ := fun z => 1 - chiC (S := S) hM hR (q := q) z) (one_sub_chiC_abs (S := S) hM hR) hA
  have hfar : ∀ y ∈ Finset.univ.filter (fun y : Bp (TT) => 1 - chiC (S := S) hM hR (q := q) y.1 ≠ 0),
      ∀ y' ∈ Finset.univ.filter (fun y : Bp (TT) => inC (S := S) hM hR (q := q) y.1 ≠ 0),
        (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 ≤ dB TT y y' := fun y hy y' hy' => by
    have h1 := dF_far_in hM hR hq (one_sub_chiC_ne hM hR (Finset.mem_filter.1 hy).2)
      (inC_ne hM hR (Finset.mem_filter.1 hy').2)
    have h2 : S.dF y.1 y'.1 ≤ (TT).dF y.1 y'.1 := dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) _ _
    exact h1.trans h2
  have hB' := BB_gain hnT hδ (fun y _ => by have := aB_pos (TT) y; positivity) hfar hB
  -- `lem:composition` with `X_□`
  have hXq' := BB_rate_mono (fun y z => dB_nonneg _ y z) hnT (fun y _ => by
    have := aB_pos (TT) y; positivity) hδq hXq
  have hC := BB_comp (aB_pos (TT)) (fun y z => dB_nonneg _ y z) (fun x y z => (TT).dF_triangle x.1 y.1 z.1) hL1 hε0
    (aB_up (TT)) (aB_dn (TT)) hnT hnT hbXq (by positivity) (by positivity : (0 : ℝ) ≤ δ / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show (1 : ℝ) / 2 * (δ / 2) / 2 = δ / 8 by ring, show ((-4 : ℤ).natAbs) = 4 by norm_num, Nat.cast_ofNat]
        exact hεT)
    (fun y => by rw [show (1 : ℝ) / 2 * (δ / 2) / 2 = δ / 8 by ring]; exact hsumT y) hXq' hB'
  rw [show ((2 : ℤ) + 2 + -4) = 0 by norm_num, show (1 - 1 / 2 : ℝ) * (δ / 2) = δ / 4 by ring,
    show ((-4 : ℤ).natAbs) = 4 by norm_num, L_cubeT hM hR hq hme heM] at hC
  have hbig : 0 ≤ cT * (S.L : ℝ) ^ 4 * (bXq * (Real.sqrt N * Kc *
      Real.exp (-(δ / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))))) := by positivity
  exact BB_given_of_local hM hR hq hme heM
    (Top := fun g => X (hmul (fun z => 1 - chiC (S := S) hM hR (q := q) z)
      (CqX hM hR hq hme heM Ωq hG U g)))
    (φ := chiC hM hR (q := q)) (ψ := inC hM hR (q := q)) (chiC_near hM hR) (inC_near hM hR) (chiC_abs hM hR) hbig
    (by positivity) hC

end WalkLocal
end CoreLean

end
