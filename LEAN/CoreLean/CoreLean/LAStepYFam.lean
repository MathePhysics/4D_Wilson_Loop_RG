module

public import CoreLean.P3Y
public import CoreLean.P3V3b
public import CoreLean.SOWFamilies
public import CoreLean.CubeRepCharts

@[expose] public section

/-! # The family of `Y` at the walk sequence of a step

BALABAN_CORE.tex, `prop:localised-action`(ii), the grid maps: `lem:walk-locality-layers` for the families of
`prop:parameter-field` uses the bounds of the family of `Y = Qh²·G·Q^*h̄²` in the two settings.
* `yfam_step` : the bounds at the walk sequence of a step, for `m'`, `M_w` large and `c_□` small. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology CompressedInverse ConcretePairing SFBounds RetainedUnit

variable {N : ℕ} [NeZero N]

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

open Classical in
/-- **The bounds of the family of `Y` at the walk sequence of a step** (see the module documentation). -/
theorem yfam_step {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) (β : ℝ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (RW : ℕ) (hRW : 2 ≤ RW) :
    ∃ (mlow mwY : ℕ) (cY : ℝ), 0 < cY ∧ ∀ mw : ℕ, mwY ≤ mw → ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L →
      10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R → (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM →
    ∀ (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (hM : 12 ≤ (TT).L ^ (TT).mM)
      (hR : 12 * (TT).L ≤ (TT).R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (TT).mM), mlow ≤ m' → e = m' + 2 →
    ∀ {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] (ccube : ℝ), ccube ≤ cY →
    ∃ (B δ : ℝ) (b : TripleIdx (walkZ hD RW) (tωG hD hRW) (walkZ hD RW) → ℝ), 0 ≤ δ ∧
      IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (Qu (hM := hM) (hR := hR) (N := N) G ccube) B 2 δ
        (tωYB hD hRW) b (tKYB hme heM hD G hG hRW) := by
  have hL1' : 1 < R₀.L := by omega
  obtain ⟨m₁, e₁, mw₁, aw₁, cw₁, Bsf, Bw, δsf, haw₁, hcw₁, hBsf, hBsfBw, hδsf, hWS⟩ :=
    walk_structure_T G hGc hG hconn R₀ h28 β hβ0 hβ1 2 two_le_two_nat
  have hBw : 0 ≤ Bw := hBsf.le.trans hBsfBw
  obtain ⟨δ₀, hδ₀def⟩ : ∃ δ : ℝ, δ = δsf / 2 ^ 15 := ⟨_, rfl⟩
  have hδ₀ : 0 < δ₀ := by rw [hδ₀def]; positivity
  have hδG : δ₀ / 4 ≤ δsf / 2 ^ 17 := le_of_eq (by rw [hδ₀def]; ring)
  obtain ⟨m₃, e₃, mw₃, Mst₃, cL, cwL, Clf, hcL, -, hClf, hLU⟩ := local_units hG hGc hconn R₀ h28 β hβ0 hβ1 δ₀ hδ₀
  obtain ⟨n0, hn0⟩ := largeFor_thr R₀ hL1' hδ₀
  obtain ⟨nM, hnM⟩ := mM_thr R₀ hL1' Mst₃
  refine ⟨m₁ + m₃ + e₁ + e₃, mw₁ + mw₃ + n0 + nM, min cw₁ cL, lt_min hcw₁ hcL, ?_⟩
  intro mw hmw S n hSL h10 h27 hsz hmw' hC hM hR e m' hme heM hml he ΩD hD hWD ccube hcc
  have hLp := S.Lpos
  have hmwS : mw ≤ S.mM := hmw'
  have hTL : (TT).L = R₀.L := hSL
  have hTm : (TT).mM = mw := rfl
  have hsplit : S.L ^ S.mM = S.L ^ (S.mM - mw) * S.L ^ mw := by rw [← pow_add, Nat.sub_add_cancel hmwS]
  have hw0 : 0 < S.L ^ mw := pow_pos hLp _
  have hR1 : (20 + 2 * RW) * S.L ≤ S.L ^ (S.mM - mw) := Nat.le_of_mul_le_mul_right (hsplit ▸ hsz) hw0
  have hsep : 27 * ((20 + 2 * RW) * (TT).L) ≤ (TT).R := Nat.mul_le_mul h27 hR1
  have hsep2 : 27 * ((20 + 2 * 2) * (TT).L) ≤ (TT).R :=
    le_trans (Nat.mul_le_mul_left 27 (Nat.mul_le_mul_right _ (by omega))) hsep
  have hT10 : 10 * (TT).L ^ (TT).mM < (TT).L ^ (TT).mT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLp hmwS)) h10
  have h120 : 120 ≤ (TT).L ^ (TT).mT := le_trans (Nat.mul_le_mul_left 10 hM) hT10.le
  have hmT : 2 ≤ (TT).mT := by
    by_contra hcon
    have h1 : S.L ^ S.mT ≤ S.L ^ mw := Nat.pow_le_pow_right hLp (by
      have : (TT).mT = S.mT := rfl
      have : e + 1 ≤ mw := heM
      omega)
    have h2 : 10 * S.L ^ mw < S.L ^ S.mT := hT10
    omega
  have h21 : 21 * R₀.L ≤ (TT).L ^ (e - m') := by
    rw [he, Nat.add_sub_cancel_left, hTL, pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hnn := RetainedSmallField.level_size_all (TT) hmT
  have hRM : 21 * ((TT).L : ℝ) * ((TT).L : ℝ) ^ (TT).mM ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) := by
    have h1 : 21 * (TT).L * (TT).L ^ (TT).mM ≤ (TT).R * (TT).L ^ (TT).mM :=
      Nat.mul_le_mul_right _ (le_trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)) hsep)
    exact_mod_cast h1
  have hmwT : mw₁ + mw₃ + n0 + nM ≤ (TT).mM := hmw
  obtain ⟨-, -, -, bG, hGf, hGx⟩ :=
    hWS (TT) hTL hM hR hme heM hT10 (by omega) (by omega) (by omega) (by omega) h21 hnn hRM hsep2 hD
  have h16 : (16 : ℝ) ≤ ellT (TT).L (TT).mT := by
    have h : (120 : ℝ) ≤ ((TT).L : ℝ) ^ (TT).mT := by exact_mod_cast h120
    show (16 : ℝ) ≤ 2 * ((TT).L : ℝ) ^ (TT).mT
    linarith only [h]
  have hWS3 : WalkSetting R₀ m₃ e₃ mw₃ Mst₃ (TT) e m' :=
    ⟨hTL, hT10, by omega, by omega, by omega, by omega, h21, hnn, hRM, hnM (TT) hTL (by omega)⟩
  obtain ⟨Cu, -, hLUS⟩ := hLU (TT).mM
  obtain ⟨-, hii, -⟩ := hLUS (TT) rfl hM hR hme heM hWS3 h16 RW hD Fact.out
  obtain ⟨-, -, -, ⟨bQ, hQf, hxQ⟩, -, ⟨bQs, hQsf, hxQs⟩⟩ := hii (walkZ hD RW) (fun _ => rfl)
  -- the expansions of `Q` and `Q^*` cut to `Ω_D`
  have hxQ' := fun Φ : Quad (TT) N => exp_sigF1
    (E := LBond (TT) → Matrix (Fin N) (Fin N) ℂ) hD
    (fun Φ => Qseq (TT) (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U) Φ
  have hxQs' := fun Φ : Quad (TT) N => exp_sigDat
    (E := Form1 N (SequenceAverages.N0 (TT))) hD
    (fun Φ => QseqStar (TT) (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U) Φ
  have hL0T : LargeFor (S := TT) δ₀ := hn0 (TT) hTL (by omega) hRM
  have hlogT : 0 ≤ Real.log (TT).L := Real.log_nonneg (by exact_mod_cast (TT).Lpos)
  have hBr4 : ((TT).toContSeq).r1 (1 / 4) (δ₀ / 4) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) := by
    have h := (hL0T 2 (by norm_num)).1
    rwa [show δ₀ / 2 ^ 2 = δ₀ / 4 by ring] at h
  have hBr8 : ((TT).toContSeq).r1 (1 / 4) (δ₀ / 8) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) := by
    have h := (hL0T 3 (by norm_num)).1
    rwa [show δ₀ / 2 ^ 3 = δ₀ / 8 by ring] at h
  have hBlog : 4 * Real.log (TT).L ≤ δ₀ / 8 * (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) := by
    have h := (hL0T 3 (by norm_num)).2.2
    rw [show δ₀ / 8 = δ₀ / 2 ^ 3 by ring]
    linarith only [h, hlogT]
  obtain ⟨bY, hYf, -⟩ := y_family_perS hG (RW := RW) (KQ := tKQ hD) (KQs := tKQs hD)
    (ωG := gwsW hD 2 two_le_two_nat) (KG := gwsK hme heM hD G hG 2 two_le_two_nat) hRW hsep hD hClf hBw hδ₀
    (hcc.trans (min_le_left _ _)) (hcc.trans (min_le_right _ _)) le_rfl le_rfl hδG hBr4 hBr8 hBlog hQf
    (fun q Φ Φ' h => by simp only [tKQ, h]) (fun Φ _ => hxQ' Φ) hQsf
    (fun q Φ Φ' h => by simp only [tKQs, h]) (fun Φ _ => hxQs' Φ) hGf
    (fun Φ h1 h2 => hGx Φ ⟨h1, h2⟩)
  exact ⟨_, _, bY, by positivity, hYf⟩

end WalkFamilies
end CoreLean
