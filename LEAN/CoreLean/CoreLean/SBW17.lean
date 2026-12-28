module

public import CoreLean.SBW16
public import CoreLean.WalkScalarFrame
public import CoreLean.WalkDirichletTransport
public import CoreLean.BlockExtensionScales
public import CoreLean.PropagatorsCorCovariance

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: a global configuration agreeing on `□̃⁵`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): the bounds of the terms of
one cube are those of `thm:walks` for the local sequence, read in the given blocks on `□`; they hold at a quadruple
admissible on `□̃⁹` since the terms read the configuration on `□̃⁵` only (SBW10, SBW13–SBW16). This file supplies, for
a configuration small on `□̃⁹` (`smallCfg`, the domain `𝔔_w(□, 0)`), a configuration `V` which agrees with it on the
bonds of `□̃⁵` and has the global properties used by those bounds:
`V = e^{iA}U₀` with `U₀ = 1^{w}` (`w` with values in `G`, so `U₀` is regular with the constant `0`) and `A` with values
in `𝔤^c`, `L^j‖A‖ ≤ 9(α + α₁)`, `A = 0` outside `□̃⁶` (`cut_extension2` with `K = 5`). By `Wf_bounds_dirichlet` (the
field at a bond of the layer `i` near `□` has `L^i‖A‖ ≤ 9L(α + α₁)`, the layers there being at most `j + 1`) the
transports of the given sequence and of the local sequence of `□` lie in `G^c` and at most double the norms; the links
lie in `G^c` and at most double the norms (`norm_Ad_exp_le`).
* `frame_global`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A global configuration agreeing on `□̃⁵`** with a configuration small on `□̃⁹`, with links and the transports of
the given and of the local sequence of `□` in `G^c`, all of which at most double the norms. -/
theorem frame_global (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
        {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] {q : Cube S hM hR}
        (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S)) {α α₁ : ℝ},
        0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
        ∃ V : Config N (SequenceAverages.N0 S),
          (∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → V μ x = U μ x) ∧
          (∀ μ x, V μ x ∈ G.complexified) ∧
          (∀ μ x (Z : Mat), ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
          (∀ y ∈ detB S.toDomSeq, ∀ x : Site (SequenceAverages.N0 S), Wf S V y x ∈ G.complexified ∧
            ∀ Z : Mat, ‖Ad (Wf S V y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
          (∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
            ∀ x : Site (SequenceAverages.N0 S),
              Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x ∈ G.complexified ∧
              ∀ Z : Mat, ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x) Z‖ ≤ 2 * ‖Z‖ ∧
                ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) := by
  obtain ⟨cW, hcW, hWf⟩ := Wf_bounds_dirichlet h₀ hh₀ G hGc (NeZero.pos N)
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  set Lr : ℝ := ((2 * h₀ + 1 : ℕ) : ℝ) with hLr
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  refine ⟨min (1 / 64) (cW / (18 * Lr ^ 2)), lt_min (by norm_num) (by positivity), ?_⟩
  intro S hSh hRM hnn hM hR e m' hme heM ΩD hD hWD q hq U α α₁ hα hα₁ hc hU
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, L_eq S, hSh]
  have hc64 : α + α₁ ≤ 1 / 64 := hc.trans (min_le_left _ _)
  have hcW' : α + α₁ ≤ cW / (18 * (S.L : ℝ) ^ 2) := by rw [← hLS]; exact hc.trans (min_le_right _ _)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hM4 : 4 ≤ S.L ^ S.mM := by omega
  obtain ⟨U0, A0, hUB, hSW⟩ := hU
  have h79 : tcube S q.1 (cubeC hM hR (q := q)) 7 ⊆ enl q 9 := tcube_mono S q.1 _ (by norm_num)
  obtain ⟨v, B, hv, hB, hB0, hagree, hval, -⟩ :=
    cut_extension2 (K := 5) (j := q.1) (c := cubeC hM hR (q := q)) G hG hM4 hα hα₁ (by linarith)
      (smallWith_mono h79 hSW)
  let w : Site (SequenceAverages.N0 S) → GLN := fun x => (v x)⁻¹
  have hw : ∀ x, w x ∈ G.carrier := fun x => G.carrier.inv_mem (hv x)
  have iso : ∀ x (Z : Mat), ‖Ad (w x) Z‖ = ‖Z‖ := fun x Z =>
    SupportCont.opNorm_Ad_unitary (G.unitary _ (hw x)) Z
  let U₀ : Config N (SequenceAverages.N0 S) := (1 : Config N (SequenceAverages.N0 S)).gauge w
  let A : Form1 N (SequenceAverages.N0 S) := fun μ x => Ad (w x) (B μ x)
  let V : Config N (SequenceAverages.N0 S) := (AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) B).gauge w
  have hV : ∀ μ x, V μ x = AverageHolo.moveC U₀ A μ x := by
    intro μ x
    show w x * (expU (Complex.I • B μ x) * 1) * (w (x + unit _ μ))⁻¹ =
      expU (Complex.I • Ad (w x) (B μ x)) * (w x * 1 * (w (x + unit _ μ))⁻¹)
    rw [mul_one, mul_one, ← Ad_smul, ← expU_conj]
    group
  have hU₀G : ∀ μ x, U₀ μ x ∈ G.carrier := fun μ x =>
    G.carrier.mul_mem (G.carrier.mul_mem (hw x) G.carrier.one_mem) (G.carrier.inv_mem (hw _))
  have hAc : ∀ μ x, A μ x ∈ G.lieC := fun μ x => CoreLean.GaugeGroup.Ad_mem_lieC_of_mem (hw x) (hB μ x)
  have hreg : (S.toDomSeq).RegWide G S.mM U₀ 0
      (dirichletRegularSites S (Set.univ : Set (Tor (ellT S.L S.mT)))) :=
    regWide_gauge_of_mem (regWide_one G S.mM _) w hw
  have hLq : (0 : ℝ) < (S.L : ℝ) ^ (q.1 : ℕ) := by positivity
  -- the field at the bonds of the layer `i` near `□`
  have hscale : ∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
      S.ef x ∈ (Set.univ : Set (Tor (ellT S.L S.mT))) →
      S.ef (x + unit _ μ) ∈ (Set.univ : Set (Tor (ellT S.L S.mT))) →
      (S.L : ℝ) ^ i * ‖A μ x‖ ≤ 9 * S.L * (α + α₁) := by
    intro i μ x hxi _ _ _
    show (S.L : ℝ) ^ i * ‖Ad (w x) (B μ x)‖ ≤ _
    rw [iso]
    by_cases h0 : B μ x = 0
    · rw [h0, norm_zero, mul_zero]; positivity
    · have hx6 : x ∈ tcube S q.1 (cubeC hM hR (q := q)) (5 + 1) := by
        by_contra hx; exact h0 (hB0 μ x hx)
      have hs := sM_pos (S := S) q.1
      have hd : dist (S.ef x) (cubeC hM hR (q := q)) < 10 * sM S q.1 := by
        have : dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((5 + 1 : ℕ) : ℝ) + 1) * sM S q.1 := hx6
        push_cast at this; linarith
      have hsc : S.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq hd
      have hi : i ≤ S.toDomSeq.sc x := ((S.toDomSeq).mem_iff x i).1 (S.mem_toDomSeq_Ω.2 hxi)
      have hLi : (S.L : ℝ) ^ i ≤ (S.L : ℝ) ^ (q.1 : ℕ) * S.L := by
        rw [← pow_succ]; exact pow_le_pow_right₀ hL1 (by omega)
      have hv9 := hval μ x
      calc (S.L : ℝ) ^ i * ‖B μ x‖ ≤ (S.L : ℝ) ^ (q.1 : ℕ) * S.L * ‖B μ x‖ :=
            mul_le_mul_of_nonneg_right hLi (norm_nonneg _)
        _ = S.L * ((S.L : ℝ) ^ (q.1 : ℕ) * ‖B μ x‖) := by ring
        _ ≤ S.L * (9 * (α + α₁)) := mul_le_mul_of_nonneg_left hv9 (by positivity)
        _ = 9 * S.L * (α + α₁) := by ring
  have hα1L : 9 * (S.L : ℝ) * (α + α₁) * S.L < cW := by
    have h := mul_le_mul_of_nonneg_left hcW' (by positivity : (0 : ℝ) ≤ 9 * (S.L : ℝ) ^ 2)
    have e1 : 9 * (S.L : ℝ) ^ 2 * (cW / (18 * (S.L : ℝ) ^ 2)) = cW / 2 := by
      field_simp; ring
    nlinarith
  obtain ⟨hWS, hWT⟩ := hWf S hSh hRM hnn hGG Fact.out U₀ 0 le_rfl hreg hU₀G (by simp; exact hcW.le) A hAc
    (9 * S.L * (α + α₁)) (by positivity) hscale hα1L V (fun μ x _ _ => hV μ x)
  refine ⟨V, ?_, ?_, ?_, hWS, hWT hM hR hme heM (Or.inl rfl) (inDdir_univ hD hq)⟩
  · -- the agreement on `□̃⁵`
    intro μ x hx hxμ
    show w x * AverageHolo.moveC 1 B μ x * (w (x + unit _ μ))⁻¹ = U μ x
    rw [hagree μ x hx hxμ]
    show (v x)⁻¹ * (v x * AverageHolo.moveC U0 A0 μ x * (v (x + unit _ μ))⁻¹) * ((v (x + unit _ μ))⁻¹)⁻¹ = U μ x
    have h59 : tcube S q.1 (cubeC hM hR (q := q)) 5 ⊆ enl q 9 := tcube_mono S q.1 _ (by norm_num)
    rw [← hUB μ x (h59 hx) (h59 hxμ)]
    group
  · -- the links lie in `G^c`
    intro μ x
    rw [hV]
    exact G.complexified.mul_mem (Subgroup.subset_closure ⟨A μ x, hAc μ x, rfl⟩) (hGG (hU₀G μ x))
  · -- the links at most double the norms
    have hBn : ∀ μ x, ‖B μ x‖ ≤ 9 / 64 := fun μ x => by
      have h1 := hval μ x
      have hLq1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ hL1
      have h2 : ‖B μ x‖ ≤ (S.L : ℝ) ^ (q.1 : ℕ) * ‖B μ x‖ := le_mul_of_one_le_left (norm_nonneg _) hLq1
      linarith
    have hE : ∀ X : Mat, ‖X‖ ≤ 9 / 64 → ∀ Z : Mat, ‖Ad (expU (Complex.I • X)) Z‖ ≤ 2 * ‖Z‖ := by
      intro X hX Z
      refine (RetainedAdmissiblePair.norm_Ad_exp_le X Z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have h18 : 2 * ‖X‖ ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      calc Real.exp (2 * ‖X‖) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h18
        _ = 2 := Real.exp_log (by norm_num)
    have hu : ∀ x, ((w x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (hw x)
    have hui : ∀ x, (((w x)⁻¹ : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x =>
      G.unitary _ (G.carrier.inv_mem (hw x))
    intro μ x Z
    have e1 : V μ x = w x * expU (Complex.I • B μ x) * (w (x + unit _ μ))⁻¹ := by
      show w x * (expU (Complex.I • B μ x) * 1) * (w (x + unit _ μ))⁻¹ = _
      rw [mul_one]
    have e2 : (V μ x)⁻¹ = w (x + unit _ μ) * expU (Complex.I • (-B μ x)) * (w x)⁻¹ := by
      rw [e1, smul_neg, ← expU_inv]
      group
    constructor
    · rw [e1, Ad_mul, Ad_mul, SupportCont.opNorm_Ad_unitary (hu x)]
      refine (hE _ (hBn μ x) _).trans ?_
      rw [SupportCont.opNorm_Ad_unitary (hui _)]
    · rw [e2, Ad_mul, Ad_mul, SupportCont.opNorm_Ad_unitary (hu _)]
      refine (hE _ (by rw [norm_neg]; exact hBn μ x) _).trans ?_
      rw [SupportCont.opNorm_Ad_unitary (hui _)]

end WalkFamilies
end CoreLean

end
