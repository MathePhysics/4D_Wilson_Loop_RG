/-
The compressed kernel of `Δ'_𝖺` of the fine model (`DeltaS` with the transports `W_𝐔`) at a small field and at its
gauge transforms (BALABAN_CORE.tex, `thm:small-field`(i) and its last sentence, in the form used by the walks): the
operator `Π_DΔ'_𝖺Π_D` is invertible on the range of `Π_D`.

* `hK_sfL`: at `e^{iX}`, `X` regular on the bonds near `Ω_D` (`ScalarHyp.hK`, from `small_field_setting`);
* `piD_AdL0`: the indicator of `Ω_D` commutes with `Ad_u`;
* `DeltaS_gauge_comm`: `Δ'_𝖺(𝐔^u)Ad_u = Ad_uΔ'_𝖺(𝐔)` for the fine model, from that of the concrete layer (`cov2_sfL`)
  and `DeltaP_eq`;
* `hK_sfG`: at `(e^{iX})^u` for the gauge transformations `u` with values in `G` (`ckern_conj_isUnit`).
-/
module

public import CoreLean.SFGaugeOps
public import CoreLean.SFOpBridge

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open AverageHolo Lattices SFBox SFBox.SeqDomBox SequenceOperators CompressedInverse ConcretePairing SmallFieldDecay

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [NeZero N]

/-- **The compressed kernel of the fine model at a small field** is invertible, for a Dirichlet domain with
`Ω_1 ⊂ Ω_D⁻` and the field given on the bonds near `Ω_D`. -/
theorem hK_sfL (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (α₁ : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))),
        (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) → RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a →
        IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq (cfgX (truncD S ΩD X)) (Wf S (cfgX (truncD S ΩD X))))) := by
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨a, ha, hX⟩ := hA 1 0 0 0 0 one_pos
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa => ?_⟩
  obtain ⟨-, hXa⟩ := hX S hS hm hR
  exact ((hXa (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa).1.toDir
    hwide).hK

/-- The indicator of `Ω_D` commutes with `Ad_u`. -/
lemma piD_AdL0 (S : SeqDom) (ΩD : Set (Site (SequenceAverages.N0 S))) (u : Site (SequenceAverages.N0 S) → GLN) :
    piD ΩD * SFCov.AdL0 S u = SFCov.AdL0 S u * piD ΩD := by
  refine LinearMap.ext fun l => ?_
  funext x
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, piD_apply]
  split_ifs
  · rfl
  · simp [Ad]

/-- **`Δ'_𝖺` of the fine model is covariant** where that of the concrete layer is: `Δ'_𝖺 = a₀²Δ'_𝖺(concrete)`
(`DeltaP_eq`). -/
lemma DeltaS_gauge_comm (S : SeqDom) (U U' : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (h : SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U' 1 * SFCov.AdL0 S u =
      SFCov.AdL0 S u * SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U 1) :
    DeltaS S.toDomSeq U' (Wf S U') * SFCov.AdL0 S u = SFCov.AdL0 S u * DeltaS S.toDomSeq U (Wf S U) := by
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have ha : a ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have e : ∀ V : Config N (SequenceAverages.N0 S), DeltaS S.toDomSeq V (Wf S V) =
      a ^ 2 • SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) V 1 := fun V => by
    rw [DeltaP_eq S V, smul_smul, mul_inv_cancel₀ ha, one_smul]
  rw [e U', e U, smul_mul_assoc, h, mul_smul_comm]
/-- **The compressed kernel of the fine model at the transforms** `(e^{iX})^u` of a small field by the gauge
transformations `u` with values in `G` is invertible. -/
theorem hK_sfG (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (α₁ : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))),
        (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) → RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a →
        (∀ μ x, X μ x ∈ G.lieC) → ∀ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) →
        IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq ((cfgX (truncD S ΩD X)).gauge u)
          (Wf S ((cfgX (truncD S ΩD X)).gauge u)))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := hK_sfL G hGc hN L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 m3, le_trans hm0 (le_max_left _ _), min a0 a3, lt_min ha0 ha3, ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hU : ∀ x, ((u x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Mat), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  have h1 := hT S hS (le_trans (le_max_left _ _) hm) hR X α₁ ΩD hwide hXr hα0 (hαa.trans (min_le_left _ _))
  obtain ⟨hDP, -⟩ := hC2 S hS (le_trans (le_max_right _ _) hm) hR X α₁ ΩD hwide hXr hα0
    (hαa.trans (min_le_right _ _)) hXc u huc hu2 1 ΩD
  exact ckern_conj_isUnit (SFCov.AdL0_mul_inv S u) (SFCov.AdL0_inv_mul S u) (piD_AdL0 S ΩD u)
    (DeltaS_gauge_comm S _ _ u hDP) h1

end SFBounds
end CoreLean

end
