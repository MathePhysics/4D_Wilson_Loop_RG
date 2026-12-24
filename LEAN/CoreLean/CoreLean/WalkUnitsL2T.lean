/-
`thm:walks`(iv) of BALABAN_CORE.tex, the bounds (vi) of `thm:propagators` for the walk terms `G'_ω`, in the block `L²`
norms `[v]_y = ‖v‖_{2,Δ(y)}`: the factors `F` and `E` are block bounds in these norms (`units_iv_F`, `units_iv_E`), with
the rate `δ_sf`, and `walk_bound` applies.

* `nrm2`: the block `L²` norm;
* `Ffac_FBound2`, `Efac_FBound2`: the block bounds of the factors;
* `walks_Gp_L2`: `[G'_ωμ]_y ≤ C_*e^{4δ}L²a_{j(y)}²(C_*e^{4δ}K_E c₁)^{|ω|}Σ_{y'}e^{-(δ/2)d(ω, y, y')}[μ]_{y'}`.
-/
module

public import CoreLean.WalkUnitsL2W

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The block `L²` norm `‖v‖_{2,Δ(y)}`. -/
def nrm2 (S : SeqDom) (v : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) : ℝ :=
  Real.sqrt (∑ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1, hs2 (v x))

lemma nrm2_nonneg (S : SeqDom) (v : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) : 0 ≤ nrm2 S v y :=
  Real.sqrt_nonneg _

/-- A form which vanishes on the block of `y` has the norm `0` there. -/
lemma nrm2_eq_zero (S : SeqDom) (v : Site (SequenceAverages.N0 S) → Mat) (y : Bp S)
    (h : ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1, v x = 0) : nrm2 S v y = 0 := by
  unfold nrm2
  rw [Finset.sum_eq_zero fun x hx => by rw [h x hx]; simp [hs2, ntr], Real.sqrt_zero]

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM)

/-- The norms `ν_z = [μ]_z` on the points of `𝐁`, `0` elsewhere. -/
def nuB (μ : Site (SequenceAverages.N0 S) → Mat) (z : Site (SequenceAverages.N0 S)) : ℝ :=
  if hz : z ∈ detB S.toDomSeq then nrm2 S μ ⟨z, hz⟩ else 0

lemma nuB_nonneg (μ : Site (SequenceAverages.N0 S) → Mat) (z : Site (SequenceAverages.N0 S)) : 0 ≤ nuB μ z := by
  unfold nuB; split_ifs; exacts [nrm2_nonneg _ _ _, le_rfl]

lemma nuB_ge {q : (WalkBridge.toScales S hM hR).Idx} (μ : Site (SequenceAverages.N0 S) → Mat)
    (z : Site (SequenceAverages.N0 S)) (hz : z ∈ ptsQ hM hR (q := q)) :
    Real.sqrt (∑ x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc z) z, hs2 (μ x')) ≤ nuB μ z := by
  have hzD : z ∈ detB S.toDomSeq := (Finset.mem_filter.1 hz).1
  simp only [nuB, dif_pos hzD, nrm2]
  exact le_rfl

lemma sum_nuB {q : (WalkBridge.toScales S hM hR).Idx} (μ : Site (SequenceAverages.N0 S) → Mat) (f : Site (SequenceAverages.N0 S) → ℝ)
    (K : ℝ) : ∑ z ∈ ptsQ hM hR (q := q), K * (f z * nuB μ z) = K * ∑ z ∈ ptsB hM hR q, f z.1 * nrm2 S μ z := by
  rw [sum_ptsQ_eq, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [nuB, dif_pos z.2]
/-- **`thm:walks`(iv), the bounds in `L²` of the walk terms**: under the hypotheses of `walks_Gp`, for every walk
`ω = (q₀, l)` and `y ∈ 𝐁`,
`[G'_ωμ]_y ≤ C_*e^{4δ}L²a_{j(y)}²(C_*e^{4δ}K_E c₁)^{|ω|}Σ_{y'}e^{-(δ/2)d(ω, y, y')}[μ]_{y'}`, the norms `[·]_y` being the
`L²` norms on the blocks, `δ = δ_sf`, `K_E = O(L⁴/L^{m_M})` (`KE2`), `c₁ = c₁(7/16, δ_sf)`. -/
theorem walks_Gp_L2 [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM), S.L = L → 3 ≤ S.mM → 2 ≤ e → m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ a →
          (∀ (q : (WalkBridge.toScales S hM hR).Idx), (WalkBridge.toDomains S hM hR).InD q →
            SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁) →
          (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ {C1 C2 : ℝ}, 0 ≤ C1 → (∀ x y, |prof x - prof y| ≤ C1 * |x - y|) → 0 ≤ C2 →
            (∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|)) →
            ∀ (q₀ : (WalkBridge.toScales S hM hR).Idx) (l : List (WalkBridge.toScales S hM hR).Idx)
              (μ : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) (Dω : Bp S → ℝ),
              (∀ y' ∈ ptsB hM hR (lastCube q₀ l), IsLow (ptsB hM hR) (fun y z => S.dF y.1 z.1) l y y' (Dω y')) →
              nrm2 S (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ l μ) y ≤
                Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * (S.L : ℝ) ^ 2 *
                    (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) *
                  (Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KE2 S C1 C2 N *
                    (S.toContSeq).c1 (7 / 16) (dsf0 S)) ^ l.length *
                  ∑ y' ∈ ptsB hM hR (lastCube q₀ l), Real.exp (-(dsf0 S / 2 * Dω y')) * nrm2 S μ y' := by
  obtain ⟨m0, hm0, a, KoW, CW', ha, hcube⟩ := cube_fine_ops_U G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 he hm hRe U α α₁ hα hα₁ hsum hsa hsmall hRM C1 C2 hC10 hC1 hC20 hC2
    q₀ l μ y Dω hD
  have data := fun (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) =>
    hcube S hM hR hme heM (r := 0) hq (by norm_num) he hSL hm hRe U α α₁ hα hα₁ hsum hsa (hsmall q hq)
  have hδ0 := dsf0_pos S
  have hCs : (0 : ℝ) ≤ Csc S N := by unfold Csc; positivity
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hKE : 0 ≤ KE2 S C1 C2 N := by unfold KE2; positivity
  have hb : 0 ≤ Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KE2 S C1 C2 N := by positivity
  have hbF : ∀ y : Bp S, 0 ≤ Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * (S.L : ℝ) ^ 2 *
      (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) := fun y => by positivity
  have hsm : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-(dsf0 S / 2 * S.dF x.1 z.1)) ≤ (S.toContSeq).c1 (7 / 16) (dsf0 S) :=
    fun x => (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by
      have h0 : (0 : ℝ) ≤ dsf0 S * S.dF x.1 z.1 := mul_nonneg hδ0.le ENNReal.toReal_nonneg
      linarith)).trans (hsum_inst S hRM x)
  rw [walkTerm_apply]
  refine walk_bound (nrm := nrm2 S) (pts := ptsB hM hR) (d := fun y z => S.dF y.1 z.1)
    (fun v y => nrm2_nonneg S v y) (fun y z => ENNReal.toReal_nonneg) hδ0
    (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U))
    (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)) hbF hb (fun q μ' y' => ?_)
    (fun q μ' y' => ?_) hsm q₀ l μ y Dω hD
  · -- the first factor
    refine ⟨fun hy => nrm2_eq_zero S _ y' fun x hx =>
      Ffac_zero hM hR hme heM U q μ' (hW_zero_of_not_ptsB hM hR q hy hx (by rw [dinf_self'' S x]; omega)), fun hy => ?_⟩
    have hyQ : y'.1 ∈ ptsQ hM hR (q := q) := (mem_ptsB hM hR).1 hy
    have hq := InD_of_ptsQ hM hR hyQ
    obtain ⟨B, u, huG, -, -, -, hGp, H, -, -, -⟩ := data q hq
    have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      fun x => G.unitary _ (huG x)
    have h1 := units_iv_F hM hR hq hme heM hM3 U B u hu H hGp hyQ μ' (nuB μ') (nuB_nonneg μ')
      (fun z hz => nuB_ge hM hR μ' z hz)
    rw [sum_nuB hM hR μ' (fun z => Real.exp (-(dsf0 (cubeLoc hM hR hme heM (r := 0) hq).toSeqDom * S.dF y'.1 z)))] at h1
    unfold nrm2
    rw [Ffac_eq_FU hM hR hme heM U hq μ']
    exact h1
  · -- the walk factors
    refine ⟨fun hy => nrm2_eq_zero S _ y' fun x hx => ?_, fun hy => ?_⟩
    · have h0 := Efac_vanish hM hR hme heM U q μ' hy
      have := norm_le_nrmB (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ') y' hx
      rw [h0] at this
      exact norm_le_zero_iff.1 this
    have hyQ : y'.1 ∈ ptsQ hM hR (q := q) := (mem_ptsB hM hR).1 hy
    have hq := InD_of_ptsQ hM hR hyQ
    obtain ⟨B, u, huG, -, -, -, hGp, H, hDl, hDg, -⟩ := data q hq
    have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      fun x => G.unitary _ (huG x)
    have h1 := units_iv_E hM hR hq hme heM hM3 U B u hu H hGp hDl hDg hC10 hC1 hC20 hC2 hyQ μ' (nuB μ')
      (nuB_nonneg μ') (fun z hz => nuB_ge hM hR μ' z hz)
    rw [sum_nuB hM hR μ' (fun z => Real.exp (-(dsf0 (cubeLoc hM hR hme heM (r := 0) hq).toSeqDom * S.dF y'.1 z)))] at h1
    unfold nrm2
    have e : ∀ x, Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ' x =
        commE S.toDomSeq U (Wf S U) (hW S hM hR q) x
          (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM)
            (hmul (hW S hM hR q) μ')) := fun x =>
      (Efac_apply hM hR hme heM U q μ' x).trans (congrArg (commE S.toDomSeq U (Wf S U) (hW S hM hR q) x)
        (GC_apply hM hR hme heM U hq (hmul (hW S hM hR q) μ')))
    simp only [e]
    exact h1

end WalkLocal
end CoreLean

end
