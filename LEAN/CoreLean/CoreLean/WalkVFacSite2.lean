/-
The term `P_{□,1}(h_□)v = DP_□D^*(h_□v) - h_□DP_□D^*v` of the factor `V_□` at a site (BALABAN_CORE.tex, the proof of
`thm:walks` for `G`: "`(P_{□,1}(h_□)v)(x) = (DP_□D^*((h_□ - h_□(x))v))(x)` by the linearity of `DP_□D^*`"), on the fine
model: the identity (`P1_eq`) and the bound through `P1_site` on the local blocks.

* `Ds1_hmul_sub`, `P1_eq`; `T3_site`.
-/
module

public import CoreLean.WalkVFacSite
public import CoreLean.WalkVFacP2

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds WalkBridge SequenceOperators CompressedInverse BlockCalc

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `D^*((h - c)v) = D^*(hv) - cD^*v`. -/
lemma Ds1_hmul_sub {n : ℕ} [NeZero n] (U : Config N n) (h : Site n → ℝ) (c : ℝ) (v : Fin 4 → Site n → Mat) :
    Ds1 1 U (fun ν => hmul (fun w => h w - c) (v ν)) = Ds1 1 U (fun ν => hmul h (v ν)) - (c : ℂ) • Ds1 1 U v := by
  have e : (fun ν => hmul (fun w => h w - c) (v ν)) = (fun ν => hmul h (v ν)) - (c : ℂ) • v := by
    funext ν w
    simp only [hmul, Pi.sub_apply, Pi.smul_apply, Complex.ofReal_sub, sub_smul]
  rw [e, ← Ds1L_apply, map_sub, map_smul]
  rfl

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

include hq in
/-- **`(DP_□D^*(h_□v) - h_□DP_□D^*v)_κ(x) = a₀^{-2}(D_κP_□D^*((h_□ - h_□(x))v))(x)`.** -/
lemma P1_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (v : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (κ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    (PTop hM hR hq hme heM hG U (HL (hW S hM hR q) v) - HL (hW S hM hR q) (PTop hM hR hq hme heM hG U v)) κ x =
      (((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹ ^ 2) • Dd true U κ (PsDT hM hR hq hme heM hG U
        (Ds1 1 U (fun ν => hmul (fun w => hW S hM hR q w - hW S hM hR q x) (v ν)))) x := by
  rw [Pi.sub_apply, Pi.sub_apply, PTop_apply hM hR hq hme heM]
  show _ - ((hW S hM hR q x : ℝ) : ℂ) • PTop hM hR hq hme heM hG U v κ x = _
  rw [PTop_apply hM hR hq hme heM, Ds1_hmul_sub, map_sub, map_smul, smul_comm, ← smul_sub]
  congr 1
  conv_rhs => rw [← DdL_apply, map_sub, map_smul]
  rfl

include hq in
/-- **The term `P_{□,1}(h_□)v` at a site** through `P1_site` with the block bound of `D_κP_□` on the local blocks. -/
theorem T3_site [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (κ : Fin 4)
    (hRMT : 2 * ((TT).L : ℝ) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (v : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
    {Ch Av Bv Kh κv γ bP ρ α c : ℝ} {pP : ℤ} (y y' : Bp TT) (x : Site (SequenceAverages.N0 S))
    (hAv : 0 ≤ Av) (hBv : 0 ≤ Bv) (hKh : 0 ≤ Kh) (hκv : 0 ≤ κv) (hγ0 : 0 ≤ γ) (hCh : 0 ≤ Ch) (hbP : 0 ≤ bP)
    (hρ : 0 ≤ ρ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ : γ ≤ ρ / 2) (hκρ : ρ / 2 ≤ κv)
    (hεs : (1 : ℤ).natAbs * (Real.log (TT).L / (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)) ≤ α * (ρ / 2) / 2)
    (hsum : ∀ y, ∑ z, Real.exp (-(α * (ρ / 2) / 2 * dB TT y z)) ≤ c)
    (hx : x ∈ Blk (TT).toDomSeq (((TT).toDomSeq).sc y.1) y.1)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hφ : ∀ w, |hW S hM hR q w - hW S hM hR q x| ≤ Kh * Real.exp (γ * (TT).dF x w))
    (hmC : ∀ μ w, |hW S hM hR q (w - unit _ μ) - hW S hM hR q w| * ((TT).L : ℝ) ^ ((TT).toDomSeq).sc w ≤ Ch)
    (hv : ∀ ν w, ‖v ν w‖ ≤ Av * ((TT).L : ℝ) ^ (2 * ((TT).toDomSeq).sc w) * Real.exp (-(κv * (TT).dF w y'.1)))
    (hDv : ∀ ν w, ‖Dfw 1 U ν (v ν) w‖ ≤ Bv * ((TT).L : ℝ) ^ ((TT).toDomSeq).sc w *
      Real.exp (-(κv * (TT).dF w y'.1)))
    (hT : BB (aB TT) (dB TT) (fun g => Dd true U κ (PsDT hM hR hq hme heM hG U g)) (nrmB TT) (nrmB TT)
      Finset.univ Finset.univ bP pP ρ) :
    ‖(PTop hM hR hq hme heM hG U (HL (hW S hM hR q) v) - HL (hW S hM hR q) (PTop hM hR hq hme heM hG U v)) κ x‖ ≤
      ‖((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹‖ ^ 2 *
        (bP * aB TT y ^ pP * (4 * (2 * Kh * Real.exp (5 * γ) * Bv * (TT).L *
          Real.exp (Real.log (TT).L / (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) + 3 * κv) + Ch * Av * Real.exp (2 * κv)) *
          (c * ((TT).L : ℝ) ^ (1 : ℤ).natAbs * (1 * 1) * aB TT y ^ (1 : ℤ) *
            Real.exp (-((1 - α) * (ρ / 2) * dB TT y y'))))) := by
  rw [P1_eq hM hR hq hme heM hG U v κ x, norm_smul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := P1_site (TT) hRMT U (hW S hM hR q) v (fun g => Dd true U κ (PsDT hM hR hq hme heM hG U g)) y y' x
    hAv hBv hKh hκv hγ0 hCh hbP hρ hα0 hα1 hγ hκρ hεs hsum hx hU hφ hmC hv hDv hT
  exact (norm_le_nrmB _ y hx).trans h1

end WalkLocal
end CoreLean

end
