/-
`thm:small-field` for `G'` of the fine model at a configuration which near the Dirichlet domain is the gauge transform
of a small field (BALABAN_CORE.tex, `lem:cube-small-field`(iii), in the form used by the walks): for a wide `Ω_D`,
a field `B` with values in `𝔤^c` regular on the bonds near `Ω_D`, a gauge transformation `u` with values in `G`, and
a configuration `𝐔` with `𝐔 = (e^{iB})^u` on the bonds based within the distance `1` of `Ω_D`:

* the compressed kernel of `Δ'_𝖺(𝐔)` is invertible (`ckern_local`, `hK_sfG`);
* `G'(𝐔) = Ad_uG'(e^{i truncD B})Ad_u⁻¹` (`Gp'_local`, `Gp'_gauge`, `cov2_sfL`);
* the scalar hypotheses `ScalarHyp` hold at `truncD B` (`small_field_setting`), which give the bounds (iv) of `G'` at
  `e^{i truncD B}` (`ScalarHyp.values`, `gradient`, `Dstar_values`, `lap`).
-/
module

public import CoreLean.SFFineLocal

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
/-- **`G'` of the fine model at a gauge transform of a small field near a wide Dirichlet domain.** -/
theorem fine_ops_sfG (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a KoW CW' : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (α₁ : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))),
        WideDom S ΩD → RegFieldOn S ΩD B α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, B μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) →
        ∀ U : Config N (SequenceAverages.N0 S), (∀ μ x, x ∈ nearD S ΩD → U μ x = (cfgX B).gauge u μ x) →
        MCond S N ∧
        IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq U (Wf S U))) ∧
        Gp' S.toDomSeq U (Wf S U) ΩD = SFCov.AdL0 S u *
          Gp' S.toDomSeq (cfgX (truncD S ΩD B)) (Wf S (cfgX (truncD S ΩD B))) ΩD * SFCov.AdL0 S (fun x => (u x)⁻¹) ∧
        ScalarHyp S (truncD S ΩD B) α₁ (Wf S (cfgX (truncD S ΩD B))) (etaW S N KoW CW' α₁) ΩD (dsf0 S) ∧
        piD ΩD * DeltaS S.toDomSeq U (Wf S U) =
          piD ΩD * DeltaS S.toDomSeq ((cfgX (truncD S ΩD B)).gauge u) (Wf S ((cfgX (truncD S ΩD B)).gauge u)) ∧
        DeltaS S.toDomSeq ((cfgX (truncD S ΩD B)).gauge u) (Wf S ((cfgX (truncD S ΩD B)).gauge u)) * SFCov.AdL0 S u =
          SFCov.AdL0 S u * DeltaS S.toDomSeq (cfgX (truncD S ΩD B)) (Wf S (cfgX (truncD S ΩD B))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, cW, KoW, CW, CW', hcW, hA⟩ := small_field_setting G hGc hN L hL
  obtain ⟨a0, ha0, hX⟩ := hA 1 0 0 0 0 one_pos
  obtain ⟨m1, -, a1, ha1, hK⟩ := hK_sfG G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m1 m3), le_trans hm0 (le_max_left _ _), min a0 (min a1 a3), KoW, CW',
    lt_min ha0 (lt_min ha1 ha3), ?_⟩
  intro S hS hm hR B α₁ ΩD hW hBr hα0 hαa hBc u huG U hU
  have hwide := hW.hwide
  have hU1 : ∀ x, ((u x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Mat), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU1 x)]; linarith [norm_nonneg Z]
  obtain ⟨hMC, hXa⟩ := hX S hS (le_trans (le_max_left _ _) hm) hR
  have H := (hXa (truncD S ΩD B) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hBr hα0) hα0
    (hαa.trans (min_le_left _ _))).1.toDir hwide
  have hUU : ∀ μ x, x ∈ nearD S ΩD → U μ x = (cfgX (truncD S ΩD B)).gauge u μ x := by
    intro μ x hx
    rw [hU μ x hx]
    show u x * cfgX B μ x * (u (x + unit _ μ))⁻¹ = u x * cfgX (truncD S ΩD B) μ x * (u (x + unit _ μ))⁻¹
    rw [cfgX_agree (truncD_of_mem hx).symm]
  have hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩD := fun x hx => (hwide x hx).1
  have hUD : ∀ μ x, x ∈ ΩD → x + unit _ μ ∈ ΩD → U μ x = (cfgX (truncD S ΩD B)).gauge u μ x :=
    fun μ x hx _ => hUU μ x (mem_nearD_of_mem hx)
  have hQp := Qpseq_local' hMC.hRM2' hMC.hn hD hW hUD
  obtain ⟨hDP, -⟩ := hC2 S hS (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hm) hR B α₁ ΩD hwide hBr
    hα0 (hαa.trans ((min_le_right _ _).trans (min_le_right _ _))) hBc u huc hu2 1 ΩD
  refine ⟨hMC, ?_, ?_, H, DeltaS_local_piD hUU hQp, DeltaS_gauge_comm S _ _ u hDP⟩
  · rw [ckern_local hUU hQp]
    exact hK S hS (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm) hR B α₁ ΩD hwide hBr hα0
      (hαa.trans ((min_le_right _ _).trans (min_le_left _ _))) hBc u huG
  · rw [Gp'_local hUU hQp]
    exact Gp'_gauge _ _ u ΩD hDP

end SFBounds
end CoreLean

end
